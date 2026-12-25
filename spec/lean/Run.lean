import Std.Data.HashMap
import Claims

/-! Runs the model on cases from the standard input. Of each round it says which lines it takes and what state they lead
to. Each step is taken twice: with the whole tree, and by the check with nothing but the last checkpoint and a witness.

  content HEX HASH, program HEX HASH, accepts HASH HEX: what the model is told of content
  round NAME, then `do LINE` for each line, then `end` -/

namespace Deals

deriving instance Hashable for Purse, Phase, Order, Right, Fund, About, Value, Key, Sums

/-- Not a safe hash, and none is needed here: it only has to tell the states of the cases apart. -/
def toy : Hashing UInt64 where
  hash
    | .nothing => 7
    | .content k v => mixHash (hash k) (hash v)
    | .leaf p x => mixHash (hash p) (mixHash x 13)
    | .node a s b t => mixHash (mixHash a (hash s)) (mixHash b (mixHash (hash t) 11))
  path k := (List.range 4).foldl (fun path n => path * 2 ^ 64 + (mixHash (hash k) (hash n)).toNat) 0

def Phase.number (phase : Phase) : Nat :=
  ([.offered, .cancelled, .ignored, .opened, .disputed, .paid, .refuted, .lapsed, .given, .funding].idxOf phase)

def Purse.words (p : Purse) : List String := [toString p.free, toString p.earned]

def leafWords : Key × Value → List String
  | (.person who, ⟨p, _, _, .person undecided judges⟩) =>
    ["person", who] ++ p.words ++ [toString undecided, if judges then "1" else "0"]
  | (.order id, ⟨reward, bond, stake, .order o⟩) =>
    ["order", id, toString o.phase.number, if o.isDoubted then "1" else "0", o.by_, o.payer, o.disputedBy, o.judgedBy,
      o.proof, o.fund] ++ [o.amount, o.paidFree, o.offered, o.since, o.fundEnds].map toString ++ reward.words ++
      bond.words ++ stake.words ++ [(o.content.map toString).getD ""]
  | (.check hash, _) => ["check", hash]
  | (.fund name, ⟨_, _, _, .fund f waiting counted⟩) =>
    ["fund", name, f.proof, f.by_] ++ [f.target, f.closes, f.due, waiting, counted].map toString ++
      match f.right with
      | some r => [r.maker, r.request] ++ [r.day, r.orders, r.counted].map toString
      | none => []
  | (.backer fund payer, ⟨_, _, _, .backer orders⟩) => ["backer", fund, payer, toString orders]
  | (.request maker request, ⟨_, _, _, .request fund⟩) => ["request", maker, request, fund]
  | _ => ["wrong"]

/-- The state as text: one line for each leaf, in the order of the lines. -/
def State.text (s : State UInt64) : String :=
  let row (words : List String) := " ".intercalate (words.map fun word => if word = "" then "-" else word)
  let m := s.money
  let head := ["ledger"] ++ [s.head.length, s.head.day, s.head.seasons].map toString ++ m.issued.words ++ m.fees.words ++
    m.expired.words ++ m.withdrawn.words
  let rows := (s.tree.leaves.map (row ∘ leafWords)).toArray.qsort (· < ·)
  "\n".intercalate (row head :: rows.toList)

def digest (text : String) : UInt64 :=
  text.toUTF8.foldl (fun hash byte => (hash ^^^ byte.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- A step that has to come before the next line. -/
def State.pending (s : State UInt64) : Option Step :=
  let find (f : Key × Value → Bool) := s.tree.leaves.find? f
  if s.head.reserved.2 > 0 then
    (find fun e => match e.2.about with | .order o => o.phase = .funding && o.fund = s.head.reserved.1 | _ => false).bind
      fun e => match e.1 with | .order id => some (.assign id) | _ => none
  else match find fun e => e.2.ends.any (· ≤ s.head.day) with
    | some (.order id, _) => some (.settle id)
    | _ => if s.head.isSeason then (find fun e => 0 < e.2.all.free).map (.expire ·.1) else none

/-- The state, and by its hash all that was hashed in this round: `Claims.hashed` of its steps. -/
structure Round where
  state : State UInt64 := {}
  hashed : Std.HashMap UInt64 (Input UInt64) := {}

/-- Both ways. If they differ, the model is wrong. No two things that were hashed may collide, or the claims would leave
it open whether they do. -/
def take (facts : Facts) (r : Round) (step : Step) : Except String (Option Round) := do
  let s := r.state
  let program := Program.step facts step
  let witness := Claims.witness toy s program
  let hashed ← (Claims.inputs toy s.tree ++ Claims.inputs toy witness).foldlM (init := r.hashed) fun hashed input =>
    let hash := toy.hash input
    match hashed[hash]? with
    | some other => if other = input then .ok hashed else .error "two things with one hash"
    | none => .ok (hashed.insert hash input)
  match run toy program s, check toy (s.checkpoint toy) program witness with
  | .ok (_, s), .ok at_ => if s.checkpoint toy = at_ then .ok (some ⟨s, hashed⟩) else .error "another state"
  | .error .rule, .error .rule => .ok none
  | whole, local_ => .error s!"whole {whole.isOk}, by itself {local_.isOk}"

/-- If nothing is left to do and the day isn't over, the model is wrong. -/
partial def finish (facts : Facts) (r : Round) : Except String Round :=
  match r.state.pending with
  | none => if Program.isFinished r.state.head r.state.tree.sums then .ok r else .error "something is left"
  | some step => do
    let some r ← take facts r step | .error "a step that has to come is refused"
    finish facts r

structure Reading where
  contents : List (String × String) := []
  programs : List String := []
  accepted : List (String × String) := []
  round : String := ""
  verdicts : String := ""
  now : Round := {}

def Reading.facts (r : Reading) : Facts where
  hash content := (r.contents.lookup content).getD ""
  isProgram := r.programs.contains
  accepts hash content := r.accepted.contains (hash, content)

partial def read (input : IO.FS.Stream) (r : Reading) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let line := (line.dropEnd 1).toString
  if line.startsWith "do " then
    let done := do
      let some s ← take r.facts r.now (.line (line.drop 3).toString) | return none
      return some (← finish r.facts s)
    match done with
    | .ok (some now) => read input { r with now, verdicts := r.verdicts.push '1' }
    | .ok none => read input { r with verdicts := r.verdicts.push '0' }
    | .error why => throw (.userError s!"round {r.round}: {line}: {why}")
  else match line.splitOn " " with
    | ["content", hex, hash] => read input { r with contents := (hex, hash) :: r.contents }
    | ["program", hex, hash] => read input { r with contents := (hex, hash) :: r.contents, programs := hex :: r.programs }
    | ["accepts", hash, hex] => read input { r with accepted := (hash, hex) :: r.accepted }
    | ["round", round] => read input { r with round, verdicts := "", now := {} }
    | ["end"] => do
      IO.println s!"{r.round} {r.verdicts} {digest r.now.state.text}"
      read input r
    | ["text"] => do
      IO.println r.now.state.text
      read input r
    | _ => throw (.userError s!"what is this? {line}")

end Deals

def main : IO Unit := do
  Deals.read (← IO.getStdin) {}
