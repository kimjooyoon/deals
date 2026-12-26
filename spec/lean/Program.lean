import Tree

namespace Deals

/-- What isn't in the tree. The first four are amounts, and the rest is about the ledger as a whole. -/
structure Money where
  issued : Purse := {}
  fees : Purse := {}
  expired : Purse := {}
  withdrawn : Purse := {}
deriving DecidableEq, Repr

structure Head where
  length : Nat := 0
  day : Nat := 0
  seasons : Nat := 0
  isSeason : Bool := false
  /-- The fund whose orders are still being given to its maker, and how many are left. -/
  reserved : String × Nat := ("", 0)
deriving DecidableEq, Repr

structure State (H : Type) where
  head : Head := {}
  money : Money := {}
  tree : Tree H := .empty

/-- All that is kept to check what comes next. -/
structure Checkpoint (H : Type) where
  head : Head
  money : Money
  root : H
  sums : Sums
deriving DecidableEq

def State.checkpoint {H : Type} (c : Hashing H) (s : State H) : Checkpoint H :=
  ⟨s.head, s.money, s.tree.hash c, s.tree.sums⟩

/-- Where amounts are. `issued` is where they come from: it counts what has left it. -/
inductive Place
  | person (who : String)
  | reward (id : String)
  | bond (id : String)
  | stake (id : String)
  | issued | fees | expired | withdrawn
deriving DecidableEq, Repr

/-- All that a program can ask or do. An amount can only move from one place to another. -/
inductive Query
  | get (key : Key)
  | sums
  | money
  | head
  | setHead (head : Head)
  | tell (key : Key) (about : Option About)
  | move (source target : Place) (part : Purse)

def Query.Answer : Query → Type
  | get _ => Option Value
  | sums => Sums
  | money => Money
  | head => Head
  | _ => Unit

inductive Program (α : Type)
  | done (a : α)
  | refuse
  | ask (q : Query) (next : q.Answer → Program α)

namespace Program
def bind {α β : Type} : Program α → (α → Program β) → Program β
  | done a, f => f a
  | refuse, _ => refuse
  | ask q next, f => ask q fun a => (next a).bind f

instance : Monad Program where
  pure := done
  bind := bind
end Program

section Run
variable {H : Type} (c : Hashing H)

def nobody : Value := {}

/-- Somebody of whom nothing is to be said has no leaf. -/
def store (t : Tree H) (k : Key) (old : Option Value) (v : Value) : Except Fault (Tree H) :=
  if v = nobody then if old = none then .ok t else t.del c k 0 else t.put c k v 0

/-- Changes the amounts of one leaf. An order has to be there. -/
def change (s : State H) (k : Key) (f : Value → Option Value) : Except Fault (State H) := do
  let old ← s.tree.get c k 0
  match k, old with
  | .person _, _ | _, some _ =>
    match f (old.getD nobody) with
    | some v => return { s with tree := ← store c s.tree k old v }
    | none => .error .rule
  | _, none => .error .rule

def outOf (s : State H) (p : Purse) : Place → Except Fault (State H)
  | .person who => change c s (.person who) fun v => do some { v with first := ← v.first.less p }
  | .reward id => change c s (.order id) fun v => do some { v with first := ← v.first.less p }
  | .bond id => change c s (.order id) fun v => do some { v with bond := ← v.bond.less p }
  | .stake id => change c s (.order id) fun v => do some { v with stake := ← v.stake.less p }
  | .issued => .ok { s with money := { s.money with issued := s.money.issued + p } }
  | .fees => match s.money.fees.less p with
    | some fees => .ok { s with money := { s.money with fees } }
    | none => .error .rule
  | .expired | .withdrawn => .error .rule

def into (s : State H) (p : Purse) : Place → Except Fault (State H)
  | .person who => change c s (.person who) fun v => some { v with first := v.first + p }
  | .reward id => change c s (.order id) fun v => some { v with first := v.first + p }
  | .bond id => change c s (.order id) fun v => some { v with bond := v.bond + p }
  | .stake id => change c s (.order id) fun v => some { v with stake := v.stake + p }
  | .issued => .error .rule
  | .fees => .ok { s with money := { s.money with fees := s.money.fees + p } }
  | .expired => .ok { s with money := { s.money with expired := s.money.expired + p } }
  | .withdrawn => .ok { s with money := { s.money with withdrawn := s.money.withdrawn + p } }

def tell (s : State H) (k : Key) (about : Option About) : Except Fault (State H) := do
  let old ← s.tree.get c k 0
  let v := old.getD nobody
  match about with
  | some about => return { s with tree := ← store c s.tree k old { v with about } }
  | none =>
    if v.all = {} then return { s with tree := ← store c s.tree k old nobody } else .error .rule

def answer (s : State H) : (q : Query) → Except Fault (q.Answer × State H)
  | .get k => do return (← s.tree.get c k 0, s)
  | .sums => .ok (s.tree.sums, s)
  | .money => .ok (s.money, s)
  | .head => .ok (s.head, s)
  | .setHead head => .ok ((), { s with head })
  | .tell k about => do return ((), ← tell c s k about)
  | .move a b p => do
    if p = {} then return ((), s)
    return ((), ← into c (← outOf c s p a) p b)

def run {α : Type} : Program α → State H → Except Fault (α × State H)
  | .done a, s => .ok (a, s)
  | .refuse, _ => .error .rule
  | .ask q next, s => do
    let (a, s) ← answer c s q
    run (next a) s

/-- The keys that a query is about. -/
def Query.touches : Query → List Key
  | .get k | .tell k _ => [k]
  | .move a b _ => (place a).toList ++ (place b).toList
  | _ => []
where
  place : Place → Option Key
    | .person who => some (.person who)
    | .reward id | .bond id | .stake id => some (.order id)
    | _ => none

/-- The keys that a program touches in this state. -/
def touched {α : Type} : Program α → State H → List Key
  | .ask q next, s =>
    q.touches ++ match answer c s q with
      | .ok (a, s) => touched (next a) s
      | .error _ => []
  | _, _ => []

/-- One step by itself: from a checkpoint and a witness that may come from anybody. -/
def check [DecidableEq H] (at_ : Checkpoint H) (p : Program Unit) (witness : Tree H) : Except Fault (Checkpoint H) :=
  if witness.isRead c ∧ witness.hash c = at_.root ∧ witness.sums = at_.sums then do
    let (_, s) ← run c p ⟨at_.head, at_.money, witness⟩
    return s.checkpoint c
  else .error .other

/-- Many steps, each with its witness, by somebody who has nothing but the first checkpoint. -/
def checkAll (checker : Checkpoint H → Program Unit → Tree H → Except Fault (Checkpoint H)) :
    Checkpoint H → List (Program Unit × Tree H) → Except Fault (Checkpoint H)
  | at_, [] => .ok at_
  | at_, (p, witness) :: rest => do checkAll checker (← checker at_ p witness) rest

/-- The same steps by who reads the whole ledger. -/
def replay : State H → List (Program Unit) → Except Fault (State H)
  | s, [] => .ok s
  | s, p :: rest => do replay (← run c p s).2 rest

end Run

end Deals
