import WitnessProofs

namespace Deals
open Claims
variable {H : Type} {c : Hashing H}

/-! ## No token is made or lost -/

@[simp] theorem add_free (p q : Purse) : (p + q).free = p.free + q.free := rfl
@[simp] theorem add_earned (p q : Purse) : (p + q).earned = p.earned + q.earned := rfl

theorem purse_eq {p q : Purse} : p = q ↔ p.free = q.free ∧ p.earned = q.earned := by
  cases p; cases q; simp

theorem less_eq {p q r : Purse} (h : p.less q = some r) : p = r + q := by
  simp only [Purse.less] at h
  split at h
  · cases h
    simp only [purse_eq, add_free, add_earned]
    omega
  · cases h

@[simp] theorem plus_all (s t : Sums) : (s.plus t).all = s.all + t.all := rfl
@[simp] theorem value_all (v : Value) : v.sums.all = v.all := rfl
@[simp] theorem empty_all : (Tree.empty : Tree H).sums.all = {} := rfl
theorem nobody_all : nobody.all = {} := rfl

theorem split_all {one other t : Tree H} {p q n d : Nat} (h : Tree.split one p other q n d = .ok t) :
    t.sums.all = one.sums.all + other.sums.all := by
  induction n generalizing d t with
  | zero => simp [Tree.split] at h
  | succ n ih =>
    simp only [Tree.split] at h
    split at h
    · cases h; rfl
    · cases h; simp only [Tree.sums, plus_all, purse_eq, add_free, add_earned]; omega
    all_goals
      obtain ⟨u, hu, h⟩ := ok_bind.1 h
      cases h
      have := ih hu
      simp only [Tree.sums, plus_all, purse_eq, add_free, add_earned] at this ⊢
      omega

theorem put_all {t t' : Tree H} {k : Key} {old : Option Value} {v : Value} {d : Nat} (hg : t.get c k d = .ok old)
    (ht : t.put c k v d = .ok t') : t'.sums.all + (old.getD nobody).all = t.sums.all + v.all := by
  induction t generalizing t' d with
  | empty => cases hg; cases ht; simp [Tree.sums, purse_eq, nobody_all]
  | cut => cases hg
  | leaf k' v' =>
    simp only [Tree.get, Tree.put] at hg ht
    split at hg
    · cases hg
      simp only [*, ite_true] at ht
      cases ht
      simp only [Tree.sums, value_all, Option.getD_some, purse_eq, add_free, add_earned]
      omega
    · split at hg
      · cases hg
      · cases hg
        simp only [*, ite_false] at ht
        simp only [split_all ht, Tree.sums, value_all, Option.getD_none, nobody_all, purse_eq, add_free, add_earned]
        omega
  | closed =>
    simp only [Tree.get, Tree.put] at hg ht
    split at hg
    · cases hg
    · cases hg
      simp only [*, ite_false] at ht
      simp only [split_all ht, Tree.sums, value_all, Option.getD_none, nobody_all, purse_eq, add_free, add_earned]
      omega
  | node l r hl hr =>
    simp only [Tree.get, Tree.put] at hg ht
    split at hg <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] at ht <;>
      obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;> cases ht
    · have := hr hg hu
      simp only [Tree.sums, plus_all, purse_eq, add_free, add_earned] at this ⊢
      omega
    · have := hl hg hu
      simp only [Tree.sums, plus_all, purse_eq, add_free, add_earned] at this ⊢
      omega

theorem join_all {l r t : Tree H} (h : Tree.join l r = .ok t) : t.sums.all = l.sums.all + r.sums.all := by
  rcases join_eq h with rfl | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp [Tree.sums, purse_eq]

theorem del_all {t t' : Tree H} {k : Key} {old : Option Value} {d : Nat} (hg : t.get c k d = .ok old)
    (ht : t.del c k d = .ok t') : t'.sums.all + (old.getD nobody).all = t.sums.all := by
  induction t generalizing t' d with
  | empty => cases hg; cases ht; rfl
  | cut => cases hg
  | leaf k' v' =>
    simp only [Tree.get, Tree.del] at hg ht
    split at hg
    · cases hg
      simp only [*, ite_true] at ht
      cases ht
      simp [Tree.sums, purse_eq]
    · split at hg
      · cases hg
      · cases hg
        simp only [*, ite_false] at ht
        cases ht
        simp [Tree.sums, purse_eq, nobody_all]
  | closed =>
    simp only [Tree.get, Tree.del] at hg ht
    split at hg
    · cases hg
    · cases hg
      simp only [*, ite_false] at ht
      cases ht
      simp [Tree.sums, purse_eq, nobody_all]
  | node l r hl hr =>
    simp only [Tree.get, Tree.del] at hg ht
    split at hg <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] at ht <;>
      obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;> rw [join_all ht]
    · have := hr hg hu
      simp only [Tree.sums, plus_all, purse_eq, add_free, add_earned] at this ⊢
      omega
    · have := hl hg hu
      simp only [Tree.sums, plus_all, purse_eq, add_free, add_earned] at this ⊢
      omega

theorem store_all {t t' : Tree H} {k : Key} {old : Option Value} {v : Value} (hg : t.get c k 0 = .ok old)
    (ht : store c t k old v = .ok t') : t'.sums.all + (old.getD nobody).all = t.sums.all + v.all := by
  simp only [store] at ht
  split at ht
  · subst v
    split at ht
    · subst old; cases ht; rfl
    · rw [del_all hg ht]; simp [nobody_all, purse_eq]
  · exact put_all hg ht

theorem change_all {s s' : State H} {k : Key} {f : Value → Option Value} (hs : change c s k f = .ok s') :
    s'.money = s.money ∧ ∃ v w, f v = some w ∧ s'.tree.sums.all + v.all = s.tree.sums.all + w.all := by
  obtain ⟨old, v, t, ho, _, hf, ht, rfl⟩ := change_eq.1 hs
  exact ⟨rfl, _, v, hf, store_all ho ht⟩

/-- What was issued is there but for this part, which is on its way. -/
def Lacks (s : State H) (p : Purse) : Prop :=
  s.money.issued = s.tree.sums.all + s.money.fees + s.money.expired + s.money.withdrawn + p

theorem outOf_lacks {s s' : State H} {p : Purse} {a : Place} (h : Balanced s) (hs : outOf c s p a = .ok s') :
    Lacks s' p := by
  simp only [Balanced, Lacks, purse_eq, add_free, add_earned] at h ⊢
  cases a <;> simp only [outOf] at hs
  case issued => cases hs; simp only [add_free, add_earned]; omega
  case expired | withdrawn => cases hs
  case fees =>
    split at hs
    · have := less_eq (by assumption)
      cases hs
      simp only [purse_eq, add_free, add_earned] at this ⊢
      omega
    · cases hs
  all_goals
    obtain ⟨hm, v, w, hf, hs⟩ := change_all hs
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
    obtain ⟨x, hx, rfl⟩ := hf
    have := less_eq hx
    simp only [hm, Value.all, purse_eq, add_free, add_earned] at this hs ⊢
    omega

theorem into_balances {s s' : State H} {p : Purse} {a : Place} (h : Lacks s p) (hs : into c s p a = .ok s') :
    Balanced s' := by
  simp only [Balanced, Lacks, purse_eq, add_free, add_earned] at h ⊢
  cases a <;> simp only [into] at hs
  case issued => cases hs
  case fees | expired | withdrawn => cases hs; simp only [add_free, add_earned]; omega
  all_goals
    obtain ⟨hm, v, w, hf, hs⟩ := change_all hs
    cases hf
    simp only [hm, Value.all, purse_eq, add_free, add_earned] at hs ⊢
    omega

theorem tell_all {s s' : State H} {k : Key} {m : Option About} (hs : tell c s k m = .ok s') :
    s'.money = s.money ∧ s'.tree.sums.all = s.tree.sums.all := by
  simp only [tell] at hs
  obtain ⟨old, ho, hs⟩ := ok_bind.1 hs
  split at hs
  · obtain ⟨t, ht, hs⟩ := ok_bind.1 hs
    cases hs
    have := store_all ho ht
    simp only [Value.all, purse_eq, add_free, add_earned] at this ⊢
    exact ⟨trivial, by omega⟩
  · split at hs
    · obtain ⟨t, ht, hs⟩ := ok_bind.1 hs
      cases hs
      have := store_all ho ht
      simp only [*, nobody_all, purse_eq, add_free, add_earned] at this ⊢
      exact ⟨trivial, by omega⟩
    · cases hs

theorem answer_balances {s s' : State H} {q : Query} {a : q.Answer} (h : Balanced s)
    (hs : answer c s q = .ok (a, s')) : Balanced s' := by
  cases q <;> simp only [answer] at hs
  case get => obtain ⟨_, _, hs⟩ := ok_bind.1 hs; cases hs; exact h
  case sums | money | head | setHead => cases hs; exact h
  case tell =>
    obtain ⟨t, ht, hs⟩ := ok_bind.1 hs
    cases hs
    obtain ⟨hm, ha⟩ := tell_all ht
    simp only [Balanced, hm, ha]
    exact h
  case move =>
    split at hs
    · cases hs; exact h
    · obtain ⟨t, ht, hs⟩ := ok_bind.1 hs
      obtain ⟨u, hu, hs⟩ := ok_bind.1 hs
      cases hs
      exact into_balances (outOf_lacks h ht) hu

theorem run_balances {α : Type} {p : Program α} {s s' : State H} {a : α} (h : Balanced s)
    (hs : run c p s = .ok (a, s')) : Balanced s' := by
  induction p generalizing s with
  | done => cases hs; exact h
  | refuse => cases hs
  | ask q next ih =>
    simp only [run] at hs
    obtain ⟨⟨b, t⟩, ht, hs⟩ := ok_bind.1 hs
    exact ih b (answer_balances h ht) hs

theorem conserved : Conserved := by
  intro H c s s' steps
  induction steps generalizing s with
  | nil => intro h hs; cases hs; exact h
  | cons p rest ih =>
    intro h hs
    obtain ⟨⟨_, t⟩, ht, hs⟩ := ok_bind.1 hs
    exact ih t (run_balances h ht) hs

end Deals
