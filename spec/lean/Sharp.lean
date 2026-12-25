import Proofs

/-! That the claims say something: proofs of the last claims, and of the one that hands over a collision. -/

namespace Deals
open Claims

theorem found : Found := by
  intro H _ c hashed
  refine ⟨fun ⟨a, ha, b, hb, hn, hh⟩ => ?_, fun a b h => ?_⟩
  · refine List.find?_isSome.2 ⟨(a, b), ?_, by simp [hn, hh]⟩
    exact List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩
  · have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨_, ha, _, hb, rfl, rfl⟩ := hm
    simp only [decide_eq_true_eq] at hp
    exact ⟨ha, hb, hp⟩

/-! ## More inputs than outputs -/

/-- Of finitely many outputs one comes twice. -/
theorem twice {H : Type} (outputs : List H) (f : Nat → H) (h : ∀ n, f n ∈ outputs) : ∃ i j, i ≠ j ∧ f i = f j := by
  classical
  induction outputs generalizing f with
  | nil => exact absurd (h 0) List.not_mem_nil
  | cons first rest ih =>
    by_cases hf : ∃ i, f i = first
    · obtain ⟨i, hi⟩ := hf
      by_cases ho : ∃ j, j ≠ i ∧ f j = first
      · obtain ⟨j, hj, he⟩ := ho
        exact ⟨j, i, hj, he.trans hi.symm⟩
      · -- After `i` the first output never comes again.
        obtain ⟨a, b, hn, he⟩ := ih (fun n => f (n + i + 1)) fun n =>
          (List.mem_cons.1 (h (n + i + 1))).resolve_left fun he => ho ⟨_, by omega, he⟩
        exact ⟨a + i + 1, b + i + 1, by omega, he⟩
    · exact ih f fun n => (List.mem_cons.1 (h n)).resolve_left fun he => hf ⟨n, he⟩

theorem somewhereSaysNothing : SomewhereSaysNothing := by
  intro H outputs h c
  obtain ⟨i, j, hn, he⟩ := twice outputs (fun n => c.hash (.leaf (.order "") { first := ⟨n, 0⟩ })) fun _ => h _
  exact ⟨_, _, by simpa using hn, he⟩

/-! ## A hash with few outputs that a proof can run -/

def number (text : String) : Nat := text.toList.foldl (fun n c => n * 256 + c.toNat) 1

def keyNumber : Key → Nat
  | .person who => number who * 2
  | .order id => number id * 2 + 1
  | _ => 0

/-- Not a safe hash, but large enough for the few things that are hashed here. -/
def few : Hashing (Fin 1000003) where
  hash
    | .nothing => 1
    | .leaf k v => Fin.ofNat _ (keyNumber k * 31337 + v.first.sum * 7919 + v.bond.sum * 104729 + v.stake.sum * 17 +
        (v.ends.getD 0) * 31 + 5)
    | .node l s r t => Fin.ofNat _ (l.val * 7001 + r.val * 60013 + s.all.sum * 13 + t.all.sum * 29 + 3)
  -- By the last letter of the name: first 0 for all, and next whether it comes after `o`.
  path k := (keyNumber k % 64) * 2 ^ 249

def person (who : String) : Tree (Fin 1000003) := .leaf (.person who) { about := .person 0 true }

deriving instance DecidableEq for Except

instance {H : Type} [DecidableEq H] (c : Hashing H) (hashed : List (Input H)) : Decidable (Collision c hashed) :=
  inferInstanceAs (Decidable (∃ a ∈ hashed, ∃ b ∈ hashed, a ≠ b ∧ c.hash a = c.hash b))

/-- To show that some checker isn't sound: where it comes to isn't where the replay does. -/
theorem unsound {H : Type} [DecidableEq H] {c : Hashing H} {checker : Checker H} (s : State H)
    (steps : List (Program Unit × Tree H)) (end_ : Checkpoint H) (h : s.tree.IsWhole)
    (hc : checkAll checker (s.checkpoint c) steps = .ok end_)
    (hr : ((replay c s (steps.map (·.1))).toOption.map (·.checkpoint c)) ≠ some end_)
    (hn : ¬Collision c (hashed c s steps)) : ¬SoundFor c checker := by
  intro hs
  rcases hs s steps end_ h hc with ⟨s', ht, _, he⟩ | hx
  · exact hr (by simp [ht, he, Except.toOption])
  · exact hn hx

theorem bites : Bites := by
  refine ⟨_, few, ?_, ?_, ?_, ?_⟩
  · exact unsound {} [(.refuse, .empty)] _ trivial rfl (by decide +kernel) (by decide +kernel)
  · -- `a` and `q` are in one branch, and the other one is empty. Without `a` only a leaf is left, and `careless` keeps a node.
    let shown := Tree.node (person "a") (person "q")
    let s : State (Fin 1000003) := { tree := .node shown .empty }
    let step := Program.forget (.person "a")
    let witness := Tree.node shown (.cut 1 {})
    let after := Tree.node (person "q") (.cut 1 {})
    have hc : checkAll (careless few) (s.checkpoint few) [(step, witness)] =
        .ok (State.checkpoint few { tree := after }) := by decide +kernel
    exact unsound s _ _ ⟨⟨trivial, trivial⟩, trivial⟩ hc (by decide +kernel) (by decide +kernel)
  · intro h
    rcases h {} {} (.done ()) trivial rfl with h | h
    · cases h
    · exact absurd h (by decide +kernel)
  · intro h
    rcases h { tree := person "a" } { tree := person "q" } trivial trivial (by decide +kernel) with h | h
    · exact absurd (congrArg (·.tree.leaves) h) (by decide +kernel)
    · exact absurd h (by decide +kernel)

/-! ## A ledger in which all of it is so -/

def lines : List String := ["grant ann 100", "deposit bob 50", "offer tidy ann 10 bob", "claim tidy bob"]
def facts : Facts := ⟨id, fun _ => false, fun _ _ => false⟩
def steps : List (Program Unit) := lines.map fun line => Program.step facts (.line line)
def last : State (Fin 1000003) := ((replay few {} steps).toOption).getD {}

/-! These are about any `x`, so that only the kernel runs the ledger: with it in the place of `x`, what makes the proof
would run it too, and takes all the memory there is. -/

theorem is_taken {α ε : Type} {x : Except ε α} (other : α) (h : x.isOk = true) : x = .ok (x.toOption.getD other) := by
  cases x with
  | ok => rfl
  | error => cases h

theorem leads {α ε : Type} {x : Except ε (Unit × α)} (h : x.isOk = true) : ∃ s, x = .ok ((), s) := by
  cases x with
  | ok x => exact ⟨x.2, rfl⟩
  | error => cases h

theorem is_there {α ε : Type} {x : Except ε (Option α)} (h : (x.toOption.bind id).isSome = true) :
    ∃ v, x = .ok (some v) := by
  cases x with
  | ok x => cases x with
    | some v => exact ⟨v, rfl⟩
    | none => cases h
  | error => cases h

theorem one_ends {leaves : List (Key × Value)} {day : Nat} (h : (leaves.any fun e => e.2.ends.any (day < ·)) = true) :
    ∃ e ∈ leaves, ∃ last, e.2.ends = some last ∧ day < last := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  obtain ⟨last, hl, h⟩ := (Option.any_eq_true _ _).1 h
  exact ⟨e, he, last, hl, of_decide_eq_true h⟩

theorem stays_whole {H : Type} {c : Hashing H} {steps : List (Program Unit)} {s : State H}
    (h : replay c {} steps = .ok s) : s.tree.IsWhole :=
  have start : (Tree.empty : Tree H).IsWhole := trivial
  replay_keeps (s := {}) (P := Tree.IsWhole) put_whole del_whole start h

theorem replayed : replay few {} steps = .ok last := by
  unfold last
  exact is_taken (x := replay few {} steps) {} (by decide +kernel)

theorem witnessed_steps {H : Type} {c : Hashing H} {steps : List (Program Unit)} {s s' : State H}
    (h : replay c s steps = .ok s') : (witnessed c s steps).map (·.1) = steps := by
  induction steps generalizing s with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨⟨_, t⟩, hr, h⟩ := ok_bind.1 h
    simp [witnessed, hr, ih h]

/-- What has to be run, for any ledger. What a proof has instead is here, away from the one that is run. -/
theorem real_if {n : Nat} {c : Hashing (Fin n)} {facts : Facts} {lines : List String} {next : String}
    {steps : List (Program Unit)} {s : State (Fin n)} (hl : steps = lines.map fun line => Program.step facts (.line line))
    (hr : replay c {} steps = .ok s) (held : s.tree.sums.all ≠ {})
    (checked : checkAll (check c) (State.checkpoint c {}) (witnessed c {} steps) = .ok (s.checkpoint c))
    (apart : ¬Collision c (hashed c {} (witnessed c {} steps))) {somebody nobody : Key}
    (is : ∃ v, s.tree.get c somebody 0 = .ok (some v)) (isnt : s.tree.get c nobody 0 = .ok none)
    (ends : ∃ e ∈ s.tree.leaves, ∃ last, e.2.ends = some last ∧ s.head.day < last)
    (goes : ∃ s', run c (Program.step facts (.line next)) s = .ok ((), s')) : Real := by
  subst hl
  have balanced : Balanced s := conserved _ c {} s _ rfl hr
  exact ⟨n, c, facts, lines, next, s, hr, stays_whole hr, balanced, held, checked, witnessed_steps hr, apart,
    ⟨_, is⟩, ⟨_, isnt⟩, ends, goes⟩

theorem real : Real := by
  have held : last.tree.sums.all ≠ {} := by decide +kernel
  have checked : checkAll (check few) (State.checkpoint few {}) (witnessed few {} steps) =
      .ok (last.checkpoint few) := by decide +kernel
  have apart : ¬Collision few (hashed few {} (witnessed few {} steps)) := by decide +kernel
  have bob : ∃ v, last.tree.get few (.person "bob") 0 = .ok (some v) := is_there (by decide +kernel)
  have eve : last.tree.get few (.person "eve") 0 = .ok none := by decide +kernel
  have ends : ∃ e ∈ last.tree.leaves, ∃ day, e.2.ends = some day ∧ last.head.day < day := one_ends (by decide +kernel)
  have next : ∃ s, run few (Program.step facts (.line "day")) last = .ok ((), s) := leads (by decide +kernel)
  exact real_if (lines := lines) rfl replayed held checked apart bob eve ends next

end Deals
