import Program

/-! The statements of the ledger as programs. What holds for any program holds for each of them.
Keys, signatures and the hash of the text are not here: the Rust checker has them, and its tests are about them. -/

namespace Deals

/-- What the content of a proof is worth, which is decided outside. -/
structure Facts where
  hash : String → String
  isProgram : String → Bool
  accepts : String → String → Bool

inductive Step
  | line (text : String)
  | settle (id : String)
  | expire (key : Key)
  | assign (id : String)

namespace Program

def get (k : Key) : Program (Option Value) := .ask (.get k) .done
def sums : Program Sums := .ask .sums .done
def money : Program Money := .ask .money .done
def head : Program Head := .ask .head .done
def setHead (h : Head) : Program Unit := .ask (.setHead h) .done
def tell (k : Key) (about : About) : Program Unit := .ask (.tell k (some about)) .done
def forget (k : Key) : Program Unit := .ask (.tell k none) .done
def move (source target : Place) (part : Purse) : Program Unit := .ask (.move source target part) .done
def need (p : Prop) [Decidable p] : Program Unit := if p then pure () else .refuse
def some_ {α : Type} : Option α → Program α
  | some a => pure a
  | none => .refuse

def fee (n : Nat) : Nat := (n * 5 + 99) / 100
def counted (reward : Purse) : Nat := reward.earned - fee reward.earned
def rest (p q : Purse) : Purse := ⟨p.free - q.free, p.earned - q.earned⟩

def amount (digits : String) : Program Nat := do
  let digits := match digits.toList with
    | '+' :: digits => digits
    | digits => digits
  need (digits.all Char.isDigit)
  let n : Nat := digits.foldl (fun (n : Nat) digit => n * 10 + (digit.toNat - '0'.toNat)) 0
  need (1 ≤ n ∧ n ≤ 1000000000)
  return n

def moreThanFee (digits : String) : Program Nat := do
  let n ← amount digits
  need (fee n < n)
  return n

def person (who : String) : Program (Purse × Nat × Bool) := do
  match ← get (.person who) with
  | some ⟨purse, _, _, .person undecided judges⟩ => return (purse, undecided, judges)
  | _ => return ({}, 0, false)

def judges (who : String) : Program Bool := do return (← person who).2.2

def findOrder (id : String) : Program (Option (Order × Value)) := do
  match ← get (.order id) with
  | some v => match v.about with
    | .order o => return some (o, v)
    | _ => return none
  | none => return none

def order (id : String) : Program (Order × Value) := do some_ (← findOrder id)

def orderIn (id : String) (phase : Phase) : Program (Order × Value) := do
  let (o, v) ← order id
  need (o.phase = phase)
  return (o, v)

def pot (name : String) : Program (Option (Fund × Nat × Nat)) := do
  match ← get (.fund name) with
  | some ⟨_, _, _, .fund f waiting counted⟩ => return some (f, waiting, counted)
  | _ => return none

def backing (fund payer : String) : Program Nat := do
  match ← get (.backer fund payer) with
  | some ⟨_, _, _, .backer n⟩ => return n
  | _ => return 0

/-- One order more or less that waits in a fund. -/
def wait (fund payer : String) (counts : Nat) (isIn : Bool) : Program Unit := do
  let change (n by_ : Nat) := if isIn then n + by_ else n - by_
  let (f, waiting, sum) ← some_ (← pot fund)
  tell (.fund fund) (.fund f (change waiting 1) (change sum counts))
  match change (← backing fund payer) 1 with
  | 0 => forget (.backer fund payer)
  | n => tell (.backer fund payer) (.backer n)

def isUndecided (o : Order) : Bool := (o.phase = .disputed || o.phase = .lapsed) && o.disputedBy = o.payer

/-- Says something new of an order, and keeps the totals that are about it. The amounts in it are as they were before
this step, or are set aside in it now. -/
def putOrder (id : String) (o : Order) (was now : Purse) : Program Unit := do
  let old ← findOrder id
  let wasUndecided := old.any fun old => isUndecided old.1
  if wasUndecided != isUndecided o then
    let (_, n, judges) ← person o.payer
    tell (.person o.payer) (.person (if isUndecided o then n + 1 else n - 1) judges)
  if let some (old, _) := old then
    if old.phase = .funding then wait old.fund old.payer (counted was) false
  if o.phase = .funding then wait o.fund o.payer (counted now) true
  let isOver := !(o.phase = .offered || o.phase = .funding || o.phase = .opened || o.phase = .disputed)
  tell (.order id) (.order { o with fundEnds := if isOver then 0 else o.fundEnds })

/-- What somebody gives, the free tokens first. -/
def pick (who : String) (n : Nat) : Program Purse := do
  let (purse, _) ← person who
  need (n ≤ purse.sum)
  return purse.part n

def handOver (source : Place) (to : String) (part : Purse) : Program Unit := do
  let charge := part.part (fee part.sum)
  move source .fees charge
  move source (.person to) (rest part charge)

/-- Out of what goes to the fees, a judge gets as much as the fee on the reward. -/
def payJudge (source : Place) (left : Purse) (who : String) (reward : Nat) : Program Purse := do
  let part := left.part (min (fee reward) left.sum)
  move source (.person who) part
  return rest left part

def payJudges (source : Place) (reward : Nat) : Purse → List String → Program Unit
  | left, [] => move source .fees left
  | left, who :: others => do payJudges source reward (← payJudge source left who reward) others

def pay (id : String) (o : Order) (v : Value) : Program Unit := do
  let charge := v.first.part (fee v.first.sum)
  let part := rest v.first charge
  putOrder id { o with phase := .paid, paidFree := part.free } v.first {}
  move (.reward id) .fees charge
  move (.reward id) (.person o.by_) part
  move (.bond id) (.person o.by_) v.bond

def refute (id : String) (o : Order) (v : Value) (judges : List String) (day : Nat) : Program Unit := do
  let part := v.bond.part (min o.amount v.bond.sum)
  putOrder id { o with phase := .refuted, since := day } v.first {}
  move (.reward id) (.person o.payer) v.first
  handOver (.bond id) o.payer part
  move (.stake id) (.person o.disputedBy) v.stake
  payJudges (.bond id) o.amount (rest v.bond part) judges

def giveBack (id : String) (o : Order) (v : Value) (phase : Phase) (day : Nat) : Program Unit := do
  putOrder id { o with phase, since := day } v.first {}
  move (.reward id) (.person o.payer) v.first

def once (name : List String) (o : Order) : Program Unit :=
  match name with
  | [] => pure ()
  | name :: _ => do
    need ((← findOrder name).isNone)
    putOrder name { o with phase := .given } {} {}

def isHex (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')
def isContent (hex : String) : Bool := hex.length ≤ 8192 && hex.length % 2 = 0 && hex.toLower.all isHex
def isProof (word : String) : Bool := word.startsWith "sha256-" || word.startsWith "check-"

def cutProof (proof : String) : Bool × String :=
  if proof.startsWith "check-" then (true, (proof.drop 6).toString) else (false, (proof.drop 7).toString)

def canProve (proof : String) : Program Unit := do
  if proof = "" then return
  let (isCheck, hash) := cutProof proof
  need (hash.length = 64 ∧ hash.all isHex)
  if isCheck then need ((← get (.check hash)).isSome)

def isRight (facts : Facts) (proof content : String) : Bool :=
  let (isCheck, hash) := cutProof proof
  if isCheck then facts.accepts hash content else facts.hash content = hash

def offer (id payer digits : String) (words : List String) (day : Nat) : Program Unit := do
  let (by_, proof) := match words.reverse with
    | last :: others => if isProof last then (others.reverse, last) else (words, "")
    | [] => ([], "")
  need (by_.length ≤ 1)
  let by_ := by_.headD ""
  need (by_ ≠ payer)
  let n ← moreThanFee digits
  canProve proof
  need ((← findOrder id).isNone)
  let part ← pick payer n
  putOrder id { by_, payer, proof, amount := n, offered := day, since := day } {} part
  move (.person payer) (.reward id) part

def cancel (id who : String) (day : Nat) : Program Unit := do
  let (o, v) ← order id
  need (o.phase = .offered ∨ o.phase = .funding)
  let mayRefuse ← if o.proof ≠ "" then pure false else if o.by_ = "" then pure true else do
    let (purse, _) ← person o.by_
    let (_, undecided, _) ← person o.payer
    pure (decide (purse.sum < 4 * o.amount) || decide (0 < undecided))
  need (who = o.payer ∨ who = o.by_ ∧ mayRefuse)
  need (o.phase = .funding ∨ o.fund = "")
  let isLate := o.phase = .offered && o.by_ ≠ "" && !mayRefuse && decide (o.since < day)
  giveBack id o v (if isLate then .ignored else .cancelled) day

def claim (id who : String) (content : List String) (day at_ : Nat) : Program Unit := do
  let (o, v) ← orderIn id .offered
  need (who ≠ o.payer ∧ (o.by_ = "" ∨ o.by_ = who) ∧ o.proof = "" ∧ content.all isContent)
  let part ← pick who (4 * o.amount)
  let content := if content = [] then none else some at_
  putOrder id { o with by_ := who, phase := .opened, since := day, content } v.first v.first
  move (.person who) (.bond id) part

def deliver (id who : String) (day : Nat) (content : Order → Program Nat) : Program Unit := do
  let (o, v) ← orderIn id .offered
  need (o.proof ≠ "" ∧ who ≠ o.payer ∧ (o.by_ = "" ∨ o.by_ = who))
  let content ← content o
  pay id { o with by_ := who, since := day, content := some content } v

def dispute (id who : String) (day : Nat) : Program Unit := do
  let (o, v) ← orderIn id .opened
  need (who ≠ o.by_ ∧ (o.disputedBy = "" ∨ o.judgedBy ≠ "" ∨ who = o.payer))
  let part ← pick who o.amount
  putOrder id { o with phase := .disputed, since := day, disputedBy := who } v.first v.first
  move (.person who) (.stake id) part

def judge (isClear : Bool) (id who : String) (day : Nat) : Program Unit := do
  let (o, v) ← orderIn id .disputed
  let people := [o.payer, o.by_, o.disputedBy]
  need (who ∉ people ∧ (← judges who))
  let out ← people.eraseDups.filterM judges
  -- Whether there is another judge: all of them, less those who can't be it.
  let hasOthers := decide (out.length + 1 < (← sums).judges)
  need (o.judgedBy ≠ who ∨ ¬hasOthers)
  if isClear then
    let charge := v.stake.part (fee v.stake.sum)
    putOrder id { o with phase := .opened, since := day, judgedBy := who, isDoubted := false } v.first v.first
    move (.stake id) (.person o.by_) (rest v.stake charge)
    payJudges (.stake id) o.amount charge [who]
  else if hasOthers ∧ ¬o.isDoubted then
    putOrder id { o with judgedBy := who, isDoubted := true, since := day } v.first v.first
  else refute id o v (if o.isDoubted then [who, o.judgedBy] else [who]) day

def accept (id who : String) (day : Nat) : Program Unit := do
  let (o, v) ← order id
  need (who = o.payer ∧ (o.phase = .opened ∨ o.phase = .disputed ∧ o.disputedBy ≠ who ∧ ¬o.isDoubted))
  move (.stake id) (.person o.disputedBy) v.stake
  pay id { o with amount := v.first.sum, since := day } v

def joinFund (id who name : String) (target closes due : Nat) (earned : String) (day : Nat) : Program Unit := do
  let (o, v) ← orderIn id .offered
  need (o.payer = who ∧ o.fund = "" ∧ o.proof ≠ "" ∧ day < closes ∧ closes < due)
  need (earned = toString v.first.earned ∧ 0 < counted v.first)
  let fund : Fund := { proof := o.proof, by_ := o.by_, target, closes, due }
  match ← pot name with
  | some (there, _) => need (there = fund)
  | none => tell (.fund name) (.fund fund 0 0)
  putOrder id { o with phase := .funding, fund := name, fundEnds := closes } v.first v.first

def reserve (name who request : String) (day : Nat) : Program Unit := do
  need ((← get (.request who request)).isNone)
  let (f, waiting, sum) ← some_ (← pot name)
  need (f.right = none ∧ day < f.closes ∧ (f.by_ = "" ∨ f.by_ = who) ∧ f.target ≤ sum)
  need ((← backing name who) = 0)
  tell (.fund name) (.fund { f with right := some ⟨who, request, day, waiting, sum⟩ } waiting sum)
  tell (.request who request) (.request name)
  setHead { ← head with reserved := (name, waiting) }

/-- The words before a `#`. `word` is the one that isn't over, from its end. This and `amount` go through characters one by
one because a proof can run that: `Claims.Real` needs it. -/
def wordsOf (word : List Char) : List Char → List String
  | [] => over
  | c :: rest => if c = '#' then over else if c.isWhitespace then over ++ wordsOf [] rest else wordsOf (c :: word) rest
where
  over := if word = [] then [] else [String.ofList word.reverse]

def words (line : String) : List String := wordsOf [] line.toList

def statement (facts : Facts) (line : String) (at_ day : Nat) : Program Unit := do
  match words line with
  | [] => pure ()
  | ["grant", who, n] => move .issued (.person who) ⟨← amount n, 0⟩
  | "deposit" :: who :: n :: name => do
    need (name.length ≤ 1)
    let n ← amount n
    once name { by_ := who, amount := n, offered := day, since := day }
    move .issued (.person who) ⟨0, n⟩
  | "pay" :: source :: to :: n :: name => do
    need (name.length ≤ 1 ∧ source ≠ to)
    let n ← moreThanFee n
    once name { payer := source, by_ := to, amount := n, offered := day, since := day }
    handOver (.person source) to (← pick source n)
  | "withdraw" :: who :: n :: name => do
    need (name.length ≤ 1)
    let n ← amount n
    once name { payer := who, amount := n, offered := day, since := day }
    move (.person who) .withdrawn ⟨0, n⟩
  | "offer" :: id :: payer :: n :: rest => do
    need (rest.length ≤ 2)
    offer id payer n rest day
  | ["cancel", id, who] => cancel id who day
  | "claim" :: id :: who :: content => do
    need (content.length ≤ 1)
    claim id who content day at_
  | ["check", program] => do
    need (isContent program ∧ facts.isProgram program)
    tell (.check (facts.hash program)) .check
  | ["prove", id, who, content] => deliver id who day fun o => do
    need (isContent content ∧ isRight facts o.proof content)
    return at_
  | ["reuse", id, who, source] => deliver id who day fun o => do
    let (paid, _) ← orderIn source .paid
    need (paid.by_ = who ∧ paid.proof = o.proof)
    some_ paid.content
  | ["judge", who] => do
    let (_, undecided, _) ← person who
    tell (.person who) (.person undecided true)
  | ["dispute", id, who] => dispute id who day
  | ["clear", id, who] => judge true id who day
  | ["refute", id, who] => judge false id who day
  | ["accept", id, who] => accept id who day
  | ["join", id, who, fund, target, closes, due, earned] => do
    joinFund id who fund (← amount target) (← amount closes) (← amount due) earned day
  | ["reserve", fund, who, request] => reserve fund who request day
  | ["day"] => do
    let h ← head
    setHead { h with day := h.day + 1 }
  | ["season"] => do
    let h ← head
    setHead { h with seasons := h.seasons + 1, isSeason := true }
    move .fees .expired ⟨(← money).fees.free, 0⟩
  | _ => .refuse

/-- Nobody said anything more until this day. -/
def settle (id : String) (day : Nat) : Program Unit := do
  let (o, v) ← order id
  need (o.ends = some day)
  if o.phase = .funding then giveBack id o v .cancelled day
  else if o.phase = .offered then giveBack id o v .ignored day
  else if o.isDoubted then refute id o v [o.judgedBy] day
  else if o.phase = .opened then pay id { o with amount := v.first.sum, since := day } v
  else do
    move (.stake id) (.person o.disputedBy) v.stake
    if o.disputedBy = o.payer then do
      giveBack id o v .lapsed day
      move (.bond id) (.person o.by_) v.bond
    else putOrder id { o with phase := .opened, judgedBy := "", since := day } v.first v.first

def expire (key : Key) (day : Nat) : Program Unit := do
  match key with
  | .person who => do
    let (purse, _) ← person who
    need (0 < purse.free)
    move (.person who) .expired ⟨purse.free, 0⟩
  | .order id => do
    let (o, v) ← order id
    need (0 < v.all.free)
    move (.bond id) .expired ⟨v.bond.free, 0⟩
    move (.stake id) .expired ⟨v.stake.free, 0⟩
    let left : Purse := ⟨0, v.first.earned⟩
    if o.phase = .offered ∧ o.fund ≠ "" then
      putOrder id { o with amount := left.earned } v.first left
      move (.reward id) .expired ⟨v.first.free, 0⟩
    else if o.phase = .offered ∨ o.phase = .funding then do
      move (.reward id) .expired ⟨v.first.free, 0⟩
      -- What waited in the fund counted as before.
      putOrder id { o with phase := .cancelled, since := day } v.first {}
      move (.reward id) (.person o.payer) left
    else move (.reward id) .expired ⟨v.first.free, 0⟩
  | _ => .refuse

def assign (id : String) (reserved : String × Nat) : Program Unit := do
  let (o, v) ← orderIn id .funding
  need (o.fund = reserved.1 ∧ 0 < reserved.2)
  let (f, _) ← some_ (← pot o.fund)
  let right ← some_ f.right
  setHead { ← head with reserved := if reserved.2 = 1 then ("", 0) else (reserved.1, reserved.2 - 1) }
  putOrder id { o with phase := .offered, by_ := right.maker, fundEnds := f.due } v.first v.first

/-- Whether the next line can come. The totals tell that nothing was left out. -/
def isFinished (h : Head) (s : Sums) : Bool := !h.isSeason && h.reserved.2 = 0 && s.ends.all (h.day < ·)

def line (facts : Facts) (text : String) : Program Unit := do
  let h ← head
  let s ← sums
  need (isFinished h s)
  setHead { h with length := h.length + text.utf8ByteSize + 1 }
  statement facts text h.length h.day

def step (facts : Facts) (step : Step) : Program Unit := do
  match step with
  | .line text => line facts text
  | .settle id => settle id (← head).day
  | .expire key => do
    let h ← head
    need h.isSeason
    expire key h.day
  | .assign id => assign id (← head).reserved
  let h ← head
  if h.isSeason ∧ (← sums).all.free = 0 then setHead { h with isSeason := false }

end Program

end Deals
