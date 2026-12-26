import Conservation

namespace Deals
open Claims
variable {H : Type} {c : Hashing H}

/-! ## What a program is told -/

theorem get_told {t : Tree H} {k : Key} {d : Nat} {found : Option Value} (h : Placed c t d)
    (hg : t.get c k d = .ok found) (v : Value) : (k, v) ∈ t.leaves ↔ found = some v := by
  induction t generalizing d with
  | empty => cases hg; simp [Tree.leaves]
  | cut => cases hg
  | closed => simp only [Tree.get] at hg; split at hg <;> cases hg; simp [Tree.leaves]
  | leaf k' v' =>
    simp only [Tree.get] at hg
    split at hg
    · cases hg; simp_all [Tree.leaves, eq_comm]
    · split at hg <;> cases hg
      simp only [Tree.leaves, List.mem_singleton, Prod.mk.injEq, reduceCtorEq, iff_false, not_and]
      intro hk
      exact absurd hk.symm (by assumption)
  | node l r hl hr =>
    simp only [Tree.get] at hg
    simp only [Tree.leaves, List.mem_append]
    split at hg
    · rw [← hr h.2.2.2 hg]
      refine ⟨fun he => he.resolve_left fun he => ?_, .inr⟩
      have := h.1 _ he
      simp_all
    · rw [← hl h.2.2.1 hg]
      refine ⟨fun he => he.resolve_right fun he => ?_, .inl⟩
      have := h.2.1 _ he
      simp_all

theorem told : Told := by
  intro H c s steps k found hs hg
  exact get_told (stays_placed hs) hg

theorem nothingLeftOut : NothingLeftOut := by
  intro H t day h
  induction t with
  | empty => simp [Tree.sums, Tree.leaves]
  | cut | closed => exact h.elim
  | leaf k v => simp [Tree.sums, Tree.leaves, Value.sums]
  | node l r hl hr =>
    simp only [Tree.leaves, List.mem_append, or_imp, forall_and, ← hl h.1, ← hr h.2, Tree.sums, Sums.plus]
    cases l.sums.ends <;> cases r.sums.ends <;> simp [earlier, Nat.lt_min]

theorem run_bind {α β : Type} (p : Program α) (f : α → Program β) (s : State H) :
    run c (p >>= f) s = run c p s >>= fun x => run c (f x.1) x.2 := by
  induction p generalizing s with
  | done | refuse => rfl
  | ask q next ih =>
    change (answer c s q >>= fun x => run c ((next x.1) >>= f) x.2) = (answer c s q >>= _) >>= _
    cases answer c s q with
    | error => rfl
    | ok x => exact ih x.1 x.2

theorem waits : Waits := by
  intro H c facts text s s' h hs
  simp only [Program.step, Program.line, run_bind] at hs
  obtain ⟨_, hs, _⟩ := ok_bind.1 hs
  obtain ⟨⟨head, _⟩, hh, hs⟩ := ok_bind.1 hs
  cases hh
  obtain ⟨⟨sums, _⟩, hh, hs⟩ := ok_bind.1 hs
  cases hh
  obtain ⟨_, hn, _⟩ := ok_bind.1 hs
  simp only [Program.need] at hn
  split at hn
  · rename_i hf
    simp only [Program.isFinished, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hf
    refine ⟨hf.1.1, hf.1.2, (nothingLeftOut H s.tree s.head.day h).1 fun first he => ?_⟩
    simpa [he] using hf.2
  · cases hn

end Deals
