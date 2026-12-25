import Ledger

/-! What is claimed, and nothing else: read this file and the definitions that it names. The proofs are in `Proofs`, and
`Axioms` compares their statements with these. `Sound` to `NothingLeftOut` are about any program, so about every statement
of the ledger and also about those that come later, and about any hash and any paths. The last three are about the claims
themselves: that they say something of a hash with outputs of a fixed length, as SHA-256 is. -/

namespace Deals.Claims

variable {H : Type}

/-- All that is hashed for the hash of a tree. The hash of a branch that isn't shown is compared with that of an empty one. -/
def inputs (c : Hashing H) : Tree H → List (Input H)
  | .empty | .cut _ _ => [.nothing]
  | .leaf k v => [.leaf (c.path k) (c.hash (.content k v)), .content k v]
  | .closed p x _ => [.leaf p x]
  | .node l r => .node (l.hash c) l.sums (r.hash c) r.sums :: (inputs c l ++ inputs c r)

/-- Two different things among these have one hash. That there are such things somewhere would say nothing: `Somewhere`. -/
def Collision (c : Hashing H) (hashed : List (Input H)) : Prop :=
  ∃ a ∈ hashed, ∃ b ∈ hashed, a ≠ b ∧ c.hash a = c.hash b

/-- All that is hashed while these steps are taken, by who has the whole state and by who has the witnesses. -/
def hashed (c : Hashing H) : State H → List (Program Unit × Tree H) → List (Input H)
  | _, [] => []
  | s, (p, witness) :: rest =>
    inputs c s.tree ++ inputs c witness ++ match run c p s with
      | .ok (_, s) => hashed c s rest
      | .error _ => []

/-- One step by itself, by some checker. -/
abbrev Checker (H : Type) := Checkpoint H → Program Unit → Tree H → Except Fault (Checkpoint H)

def SoundFor (c : Hashing H) (checker : Checker H) : Prop :=
  ∀ (s : State H) (steps : List (Program Unit × Tree H)) (end_ : Checkpoint H),
    s.tree.IsWhole → checkAll checker (s.checkpoint c) steps = .ok end_ →
    (∃ s', replay c s (steps.map (·.1)) = .ok s' ∧ s'.tree.IsWhole ∧ s'.checkpoint c = end_) ∨
      Collision c (hashed c s steps)

/-- Checking each step by itself is as good as reading the whole ledger: whatever the witnesses, who comes to a
checkpoint in this way comes to that of the state to which the same steps lead who has all of it. -/
def Sound : Prop := ∀ (H : Type) [DecidableEq H] (c : Hashing H), SoundFor c (check c)

/-- The witness that shows no more than what the step touches and what is beside the way to it. -/
def witness (c : Hashing H) (s : State H) (p : Program Unit) : Tree H := s.tree.show_ c (touched c p s) 0

def CompleteFor (c : Hashing H) (checker : Checker H) : Prop :=
  ∀ (steps : List (Program Unit)) (s s' : State H) (p : Program Unit),
    replay c {} steps = .ok s → run c p s = .ok ((), s') →
      checker (s.checkpoint c) p (witness c s p) = .ok (s'.checkpoint c) ∨
        Collision c (inputs c s.tree ++ inputs c (witness c s p))

/-- The other direction, in every state that a ledger can come to: what the whole ledger takes is taken with that witness.
Who holds the state can always make it. -/
def Complete : Prop := ∀ (H : Type) [DecidableEq H] (c : Hashing H), CompleteFor c (check c)

/-- And nobody else can make that witness large, whatever they have written into the ledger. If a step touches no more
than these keys, its witness shows what so many leaves say, and besides that at most 1024 pieces for each key, of which
every one takes a room that has a bound: four for each of the 256 levels that a way can have. -/
def Small : Prop :=
  ∀ (H : Type) (c : Hashing H) (steps : List (Program Unit)) (s : State H) (p : Program Unit) (keys : List Key),
    replay c {} steps = .ok s → (∀ k ∈ touched c p s, k ∈ keys) →
      (witness c s p).opened ≤ keys.length ∧ (witness c s p).pieces ≤ 3 + 1024 * keys.length

def OneStateFor (c : Hashing H) (checkpoint : State H → Checkpoint H) : Prop :=
  ∀ s s' : State H, s.tree.IsWhole → s'.tree.IsWhole → checkpoint s = checkpoint s' →
    s = s' ∨ Collision c (inputs c s.tree ++ inputs c s'.tree)

/-- One checkpoint is of one state. -/
def OneState : Prop := ∀ (H : Type) (c : Hashing H), OneStateFor c (·.checkpoint c)

/-- Hands over the two things, if there are two. -/
def pair [DecidableEq H] (c : Hashing H) (hashed : List (Input H)) : Option (Input H × Input H) :=
  (hashed.flatMap fun a => hashed.map (a, ·)).find? fun (a, b) => a ≠ b ∧ c.hash a = c.hash b

/-- So a collision in the claims above is one that anybody can find in what they hashed. -/
def Found : Prop :=
  ∀ (H : Type) [DecidableEq H] (c : Hashing H) (hashed : List (Input H)),
    (Collision c hashed → (pair c hashed).isSome) ∧
      ∀ a b, pair c hashed = some (a, b) → a ∈ hashed ∧ b ∈ hashed ∧ a ≠ b ∧ c.hash a = c.hash b

/-- What was issued is with somebody, set aside, or gone, for free and other tokens each. -/
def Balanced (s : State H) : Prop :=
  s.money.issued = s.tree.sums.all + s.money.fees + s.money.expired + s.money.withdrawn

/-- No program can make or lose a token. -/
def Conserved : Prop :=
  ∀ (H : Type) (c : Hashing H) (s s' : State H) (steps : List (Program Unit)),
    Balanced s → replay c s steps = .ok s' → Balanced s'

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

/-- Two things somewhere have one hash. -/
def Somewhere (c : Hashing H) : Prop := ∃ a b, a ≠ b ∧ c.hash a = c.hash b

/-- Why the claims name the list of what was hashed: of any hash with finitely many outputs this holds with nothing broken,
since there are more inputs than outputs. A claim that ends in `∨ Somewhere c` is true of SHA-256 whatever is before it. -/
def SomewhereSaysNothing : Prop :=
  ∀ (H : Type) (outputs : List H), (∀ h, h ∈ outputs) → ∀ c : Hashing H, Somewhere c

/-- The check without the test that a branch which isn't shown isn't an empty one. -/
def careless [DecidableEq H] (c : Hashing H) : Checker H := fun at_ p witness =>
  if witness.hash c = at_.root ∧ witness.sums = at_.sums then do
    let (_, s) ← run c p ⟨at_.head, at_.money, witness⟩
    return s.checkpoint c
  else .error .other

/-- There is a hash with finitely many outputs of which the claims are false as soon as the checker takes everything, takes
an empty branch for one that isn't shown, or refuses everything, or as soon as the root isn't in the checkpoint. With
`Somewhere` in the place of `Collision` nobody could prove this. -/
def Bites : Prop :=
  ∃ (n : Nat) (c : Hashing (Fin n)),
    ¬SoundFor c (fun at_ _ _ => .ok at_) ∧ ¬SoundFor c (careless c) ∧ ¬CompleteFor c (fun _ _ _ => .error .other) ∧
      ¬OneStateFor c fun s => { s.checkpoint c with root := c.hash .nothing }

/-- The steps, each with its witness. -/
def witnessed (c : Hashing H) : State H → List (Program Unit) → List (Program Unit × Tree H)
  | _, [] => []
  | s, p :: rest => (p, witness c s p) :: match run c p s with
    | .ok (_, s) => witnessed c s rest
    | .error _ => []

/-- All that the claims suppose is so at once, in a ledger with lines as people write them and a hash with finitely many
outputs: the replay takes the lines, the checks do, nothing that was hashed collides, somebody is there and somebody
isn't, an order is open that ends on a later day, tokens are with people and set aside, and the next line is taken. -/
def Real : Prop :=
  ∃ (n : Nat) (c : Hashing (Fin n)) (facts : Facts) (lines : List String) (next : String) (s : State (Fin n)),
    let steps := lines.map fun line => Program.step facts (.line line)
    let checked := witnessed c {} steps
    replay c {} steps = .ok s ∧ s.tree.IsWhole ∧ Balanced s ∧ s.tree.sums.all ≠ {} ∧
      checkAll (check c) (State.checkpoint c {}) checked = .ok (s.checkpoint c) ∧ checked.map (·.1) = steps ∧
      ¬Collision c (hashed c {} checked) ∧
      (∃ k v, s.tree.get c k 0 = .ok (some v)) ∧ (∃ k, s.tree.get c k 0 = .ok none) ∧
      (∃ e ∈ s.tree.leaves, ∃ last, e.2.ends = some last ∧ s.head.day < last) ∧
      ∃ s', run c (Program.step facts (.line next)) s = .ok ((), s')

end Deals.Claims
