/-! The state of a ledger as a tree under one hash, and programs that read and change it.
The hash of a node, and the path of a key, are parameters: nothing is assumed of them. -/

namespace Deals

structure Purse where
  free : Nat := 0
  earned : Nat := 0
deriving DecidableEq, Repr

namespace Purse
def sum (p : Purse) : Nat := p.free + p.earned
instance : Add Purse := ⟨fun p q => ⟨p.free + q.free, p.earned + q.earned⟩⟩
/-- What is left, or nothing if it isn't there. -/
def less (p q : Purse) : Option Purse :=
  if q.free ≤ p.free ∧ q.earned ≤ p.earned then some ⟨p.free - q.free, p.earned - q.earned⟩ else none
/-- As much as this, the free ones first. -/
def part (p : Purse) (n : Nat) : Purse := ⟨min n p.free, n - min n p.free⟩
end Purse

inductive Phase
  | offered | cancelled | ignored | opened | disputed | paid | refuted | lapsed | given | funding
deriving DecidableEq, Repr

structure Order where
  phase : Phase := .offered
  isDoubted : Bool := false
  by_ : String := ""
  payer : String := ""
  disputedBy : String := ""
  judgedBy : String := ""
  proof : String := ""
  fund : String := ""
  amount : Nat := 0
  paidFree : Nat := 0
  offered : Nat := 0
  since : Nat := 0
  fundEnds : Nat := 0
  content : Option Nat := none
deriving DecidableEq, Repr

structure Right where
  maker : String
  request : String
  day : Nat
  orders : Nat
  counted : Nat
deriving DecidableEq, Repr

structure Fund where
  proof : String
  by_ : String
  target : Nat
  closes : Nat
  due : Nat
  right : Option Right := none
deriving DecidableEq, Repr

/-- What a leaf says besides amounts. -/
inductive About
  | person (undecided : Nat) (judges : Bool)
  | order (order : Order)
  | check
  | fund (fund : Fund) (waiting counted : Nat)
  | backer (orders : Nat)
  | request (fund : String)
deriving DecidableEq, Repr

/-- A person has one purse. An order has three: the reward, the bond and the stake. -/
structure Value where
  first : Purse := {}
  bond : Purse := {}
  stake : Purse := {}
  about : About := .person 0 false
deriving DecidableEq, Repr

inductive Key
  | person (who : String)
  | order (id : String)
  | check (hash : String)
  | fund (name : String)
  | backer (fund payer : String)
  | request (maker request : String)
deriving DecidableEq, Repr

def window : Nat := 7
def judgeWindow : Nat := 14

/-- The day on which an order ends if nobody says anything. -/
def Order.ends (o : Order) : Option Nat :=
  match o.phase with
  | .opened => some (o.since + window)
  | .disputed => some (o.since + if o.isDoubted then window else judgeWindow)
  | .offered | .funding => if o.fund = "" then none else some o.fundEnds
  | _ => none

/-- What a branch holds in all. -/
structure Sums where
  all : Purse := {}
  judges : Nat := 0
  ends : Option Nat := none
deriving DecidableEq, Repr

def earlier : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

def Sums.plus (s t : Sums) : Sums := ⟨s.all + t.all, s.judges + t.judges, earlier s.ends t.ends⟩

def Value.all (v : Value) : Purse := v.first + v.bond + v.stake

def Value.ends (v : Value) : Option Nat :=
  match v.about with
  | .order o => o.ends
  | _ => none

def Value.sums (v : Value) : Sums :=
  ⟨v.all, match v.about with | .person _ true => 1 | _ => 0, v.ends⟩

inductive Tree (H : Type)
  | empty
  | leaf (key : Key) (value : Value)
  | node (left right : Tree H)
  /-- A branch that isn't shown: its hash and what it holds in all. -/
  | cut (hash : H) (sums : Sums)
  /-- A leaf that is only beside a way: where it is, the hash of what it says, and what it holds. -/
  | closed (path : Nat) (content : H) (sums : Sums)

/-- What is hashed. A leaf is hashed twice, so that it can be shown where it is and not what it says. -/
inductive Input (H : Type)
  | nothing
  | content (key : Key) (value : Value)
  | leaf (path : Nat) (content : H)
  | node (left : H) (leftSums : Sums) (right : H) (rightSums : Sums)
deriving DecidableEq

/-- Any hash, and any path of 256 bits for a key. -/
structure Hashing (H : Type) where
  hash : Input H → H
  path : Key → Nat

def bit (path depth : Nat) : Bool := path.testBit (255 - depth)

inductive Fault
  /-- The ledger refuses it. -/
  | rule
  /-- The witness doesn't show something. -/
  | missing
  /-- Two keys have one path. -/
  | collision
  /-- It isn't of this state. -/
  | other
deriving DecidableEq, Repr

namespace Tree
variable {H : Type}

def sums : Tree H → Sums
  | empty => {}
  | leaf _ v => v.sums
  | node l r => l.sums.plus r.sums
  | cut _ s | closed _ _ s => s

def hash (c : Hashing H) : Tree H → H
  | empty => c.hash .nothing
  | leaf k v => c.hash (.leaf (c.path k) (c.hash (.content k v)))
  | node l r => c.hash (.node (l.hash c) l.sums (r.hash c) r.sums)
  | cut h _ => h
  | closed p x _ => c.hash (.leaf p x)

def leaves : Tree H → List (Key × Value)
  | leaf k v => [(k, v)]
  | node l r => l.leaves ++ r.leaves
  | _ => []

/-- Nothing is cut off or closed: who keeps the state has this one. -/
def IsWhole : Tree H → Prop
  | node l r => l.IsWhole ∧ r.IsWhole
  | cut _ _ | closed _ _ _ => False
  | _ => True

def get (c : Hashing H) : Tree H → Key → Nat → Except Fault (Option Value)
  | empty, _, _ => .ok none
  | leaf k' v, k, _ => if k' = k then .ok (some v) else if c.path k' = c.path k then .error .collision else .ok none
  | node l r, k, d => if bit (c.path k) d then r.get c k (d + 1) else l.get c k (d + 1)
  | cut _ _, _, _ => .error .missing
  | closed p _ _, k, _ => if p = c.path k then .error .missing else .ok none

/-- Two leaves at one place go down until their paths part. -/
def split (one : Tree H) (p : Nat) (other : Tree H) (q : Nat) : Nat → Nat → Except Fault (Tree H)
  | 0, _ => .error .collision
  | n + 1, d =>
    match bit p d, bit q d with
    | false, true => .ok (node one other)
    | true, false => .ok (node other one)
    | false, false => do .ok (node (← split one p other q n (d + 1)) empty)
    | true, true => do .ok (node empty (← split one p other q n (d + 1)))

def put (c : Hashing H) : Tree H → Key → Value → Nat → Except Fault (Tree H)
  | empty, k, v, _ => .ok (leaf k v)
  | leaf k' v', k, v, d =>
    if k' = k then .ok (leaf k v) else split (leaf k v) (c.path k) (leaf k' v') (c.path k') (256 - d) d
  | node l r, k, v, d =>
    if bit (c.path k) d then do .ok (node l (← r.put c k v (d + 1))) else do .ok (node (← l.put c k v (d + 1)) r)
  | cut _ _, _, _, _ => .error .missing
  | closed p x s, k, v, d =>
    if p = c.path k then .error .missing else split (leaf k v) (c.path k) (closed p x s) p (256 - d) d

/-- A branch with one leaf is that leaf. If it isn't shown what is there, nobody can tell. -/
def join : Tree H → Tree H → Except Fault (Tree H)
  | empty, cut _ _ | cut _ _, empty => .error .missing
  | empty, leaf k v | leaf k v, empty => .ok (leaf k v)
  | empty, closed p x s | closed p x s, empty => .ok (closed p x s)
  | l, r => .ok (node l r)

def del (c : Hashing H) : Tree H → Key → Nat → Except Fault (Tree H)
  | empty, _, _ => .ok empty
  | leaf k' v, k, _ => .ok (if k' = k then empty else leaf k' v)
  | node l r, k, d =>
    if bit (c.path k) d then do join l (← r.del c k (d + 1)) else do join (← l.del c k (d + 1)) r
  | cut _ _, _, _ => .error .missing
  | closed p x s, k, _ => if p = c.path k then .error .missing else .ok (closed p x s)

/-- No branch that isn't shown has the hash of an empty one. Every reader checks this. -/
def isRead [DecidableEq H] (c : Hashing H) : Tree H → Bool
  | node l r => l.isRead c && r.isRead c
  | cut h _ => h != c.hash .nothing
  | _ => true

/-- The witness: what is on the way to these keys, what kind of tree is beside that way, and of the rest its hash and
sums. A leaf is shown with what it says only if one of the ways ends there. -/
def show_ (c : Hashing H) : Tree H → List Key → Nat → Tree H
  | node l r, ks, d =>
    let side (t : Tree H) (shown : Tree H) (mine others : List Key) : Tree H :=
      if mine = [] ∧ others = [] then
        match t with
        | empty => empty
        | t => cut (t.hash c) t.sums
      else shown
    let right := ks.filter fun k => bit (c.path k) d
    let left := ks.filter fun k => !bit (c.path k) d
    node (side l (l.show_ c left (d + 1)) left right) (side r (r.show_ c right (d + 1)) right left)
  | leaf k v, ks, _ =>
    if ks.any fun k' => c.path k' = c.path k then leaf k v else closed (c.path k) (c.hash (.content k v)) v.sums
  | t, _, _ => t

/-- Of how many pieces a tree is written. All but the open leaves take a room that has a bound: hashes and totals. -/
def pieces : Tree H → Nat
  | node l r => 1 + l.pieces + r.pieces
  | _ => 1

/-- How many leaves are shown with what they say. -/
def opened : Tree H → Nat
  | node l r => l.opened + r.opened
  | leaf _ _ => 1
  | _ => 0

end Tree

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
