import Ledger

/-! What is claimed, and nothing else: read this file and the definitions that it names. The proofs are in `Proofs`, and
`Axioms` compares their statements with these. Every claim but the last is about any program, so about every statement of
the ledger and also about those that come later, and all are about any hash and any paths. -/

namespace Deals.Claims

variable {H : Type}

/-- Two different things with one hash. The claims below hand them over instead of assuming that there are none. -/
def Collision (c : Hashing H) : Prop := ∃ a b, a ≠ b ∧ c.hash a = c.hash b

/-- Checking each step by itself is as good as reading the whole ledger: whatever the witnesses, who comes to a
checkpoint in this way comes to that of the state to which the same steps lead who has all of it. -/
def Sound : Prop :=
  ∀ (H : Type) [DecidableEq H] (c : Hashing H) (s : State H) (steps : List (Program Unit × Tree H)) (end_ : Checkpoint H),
    s.tree.IsWhole → checkAll c (s.checkpoint c) steps = .ok end_ →
    (∃ s', replay c s (steps.map (·.1)) = .ok s' ∧ s'.tree.IsWhole ∧ s'.checkpoint c = end_) ∨ Collision c

/-- The other direction: what the whole ledger takes is taken with the witness that shows no more than what the step
touches and what is beside the way to it. Who holds the state can always make it. -/
def Complete : Prop :=
  ∀ (H : Type) [DecidableEq H] (c : Hashing H) (s s' : State H) (p : Program Unit),
    s.tree.IsWhole → run c p s = .ok ((), s') →
    check c (s.checkpoint c) p (s.tree.show_ c (touched c p s) 0) = .ok (s'.checkpoint c) ∨ Collision c

/-- One checkpoint is of one state. -/
def OneState : Prop :=
  ∀ (H : Type) (c : Hashing H) (s s' : State H),
    s.tree.IsWhole → s'.tree.IsWhole → s.checkpoint c = s'.checkpoint c → s = s' ∨ Collision c

/-- What was issued is with somebody, set aside, or gone, for free and other tokens each. -/
def Balanced (s : State H) : Prop :=
  s.money.issued = s.tree.sums.all + s.money.fees + s.money.expired + s.money.withdrawn

/-- No program can make or lose a token. -/
def Conserved : Prop :=
  ∀ (H : Type) (c : Hashing H) (s s' : State H) (steps : List (Program Unit)),
    Balanced s → replay c s steps = .ok s' → Balanced s'

/-- Every leaf is where the path of its key leads. -/
def Placed (c : Hashing H) : Tree H → Nat → Prop
  | .node l r, d =>
    (∀ e ∈ l.leaves, bit (c.path e.1) d = false) ∧ (∀ e ∈ r.leaves, bit (c.path e.1) d = true) ∧
      Placed c l (d + 1) ∧ Placed c r (d + 1)
  | _, _ => True

/-- What a program is told of a key is all there is of it in the state: if nothing, no leaf has the key, and if there is
a leaf, every leaf with that key says the same. This stays so from the empty ledger on. -/
def Told : Prop :=
  ∀ (H : Type) (c : Hashing H) (s : State H) (steps : List (Program Unit)) (k : Key) (found : Option Value),
    replay c {} steps = .ok s → s.tree.get c k 0 = .ok found → ∀ v, (k, v) ∈ s.tree.leaves ↔ found = some v

/-- The totals at the root leave nothing out: the first day on which something ends is later than this one exactly if
each leaf says so. -/
def NothingLeftOut : Prop :=
  ∀ (H : Type) (t : Tree H) (day : Nat), t.IsWhole →
    ((∀ first, t.sums.ends = some first → day < first) ↔
      ∀ e ∈ t.leaves, ∀ last, e.2.ends = some last → day < last)

/-- So no line of the ledger is taken while something of today is open: no season is ending, no order waits for the maker
who reserved its fund, and every order that ends does so on a later day. -/
def Waits : Prop :=
  ∀ (H : Type) (c : Hashing H) (facts : Facts) (text : String) (s s' : State H), s.tree.IsWhole →
    run c (Program.step facts (.line text)) s = .ok ((), s') →
    s.head.isSeason = false ∧ s.head.reserved.2 = 0 ∧ ∀ e ∈ s.tree.leaves, ∀ last, e.2.ends = some last → s.head.day < last

end Deals.Claims
