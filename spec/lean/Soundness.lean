import ViewProofs

namespace Deals
open Claims
variable {H : Type} {c : Hashing H}

/-! ## What stays true of a tree through any program -/

section Keeps
variable {P : Tree H → Prop}
  (hput : ∀ {t t' k v}, P t → Tree.put c t k v 0 = .ok t' → P t')
  (hdel : ∀ {t t' k}, P t → Tree.del c t k 0 = .ok t' → P t')
include hput hdel

theorem store_keeps {t t' : Tree H} {k : Key} {old : Option Value} {v : Value} (h : P t)
    (ht : store c t k old v = .ok t') : P t' := by
  simp only [store] at ht
  split at ht
  · split at ht
    · cases ht; exact h
    · exact hdel h ht
  · exact hput h ht

theorem change_keeps {s s' : State H} {k : Key} {f : Value → Option Value} (h : P s.tree)
    (hs : change c s k f = .ok s') : P s'.tree := by
  obtain ⟨_, _, _, _, _, _, ht, rfl⟩ := change_eq.1 hs
  exact store_keeps hput hdel h ht

theorem answer_keeps {s s' : State H} {q : Query} {a : q.Answer} (h : P s.tree)
    (hs : answer c s q = .ok (a, s')) : P s'.tree := by
  cases q <;> simp only [answer] at hs
  case get => obtain ⟨_, _, hs⟩ := ok_bind.1 hs; cases hs; exact h
  case sums | money | head | setHead => cases hs; exact h
  case tell k m =>
    obtain ⟨t, ht, hs⟩ := ok_bind.1 hs
    cases hs
    simp only [tell] at ht
    obtain ⟨_, _, ht⟩ := ok_bind.1 ht
    split at ht
    · obtain ⟨_, hx, ht⟩ := ok_bind.1 ht
      cases ht; exact store_keeps hput hdel h hx
    · split at ht
      · obtain ⟨_, hx, ht⟩ := ok_bind.1 ht
        cases ht; exact store_keeps hput hdel h hx
      · cases ht
  case move a b p =>
    split at hs
    · cases hs; exact h
    · obtain ⟨t, ht, hs⟩ := ok_bind.1 hs
      obtain ⟨u, hu, hs⟩ := ok_bind.1 hs
      cases hs
      have h : P t.tree := by
        cases a <;> simp only [outOf] at ht <;> try exact change_keeps hput hdel h ht
        · cases ht; exact h
        · split at ht <;> cases ht; exact h
        all_goals cases ht
      cases b <;> simp only [into] at hu <;> try exact change_keeps hput hdel h hu
      all_goals cases hu; try exact h

theorem run_keeps {α : Type} {p : Program α} {s s' : State H} {a : α} (h : P s.tree)
    (hs : run c p s = .ok (a, s')) : P s'.tree := by
  induction p generalizing s with
  | done => cases hs; exact h
  | refuse => cases hs
  | ask q next ih =>
    simp only [run] at hs
    obtain ⟨⟨b, t⟩, ht, hs⟩ := ok_bind.1 hs
    exact ih b (answer_keeps hput hdel h ht) hs

theorem replay_keeps {steps : List (Program Unit)} {s s' : State H} (h : P s.tree)
    (hs : replay c s steps = .ok s') : P s'.tree := by
  induction steps generalizing s with
  | nil => cases hs; exact h
  | cons p rest ih =>
    obtain ⟨⟨_, t⟩, ht, hs⟩ := ok_bind.1 hs
    exact ih (run_keeps hput hdel h ht) hs

end Keeps

theorem put_whole {t t' : Tree H} {k : Key} {v : Value} {d : Nat} (h : t.IsWhole) (ht : t.put c k v d = .ok t') :
    t'.IsWhole := by
  induction t generalizing d t' with
  | empty => cases ht; trivial
  | leaf => simp only [Tree.put] at ht; split at ht; · cases ht; trivial
            · refine split_whole ?_ ?_ ht <;> trivial
  | cut | closed => exact h.elim
  | node l r hl hr =>
    simp only [Tree.put] at ht
    split at ht <;> obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;> cases ht
    · exact ⟨h.1, hr h.2 hu⟩
    · exact ⟨hl h.1 hu, h.2⟩

/-- One leaf, with or without what it says. -/
def IsTip : Tree H → Prop
  | .leaf _ _ | .closed _ _ _ => True
  | _ => False

theorem join_eq {l r t : Tree H} (h : Tree.join l r = .ok t) :
    t = .node l r ∨ (l = .empty ∧ t = r ∧ IsTip r) ∨ (r = .empty ∧ t = l ∧ IsTip l) := by
  cases l <;> cases r <;> simp only [Tree.join, reduceCtorEq, Except.ok.injEq] at h <;> subst h <;> simp [IsTip]

theorem del_whole {t t' : Tree H} {k : Key} {d : Nat} (h : t.IsWhole) (ht : t.del c k d = .ok t') : t'.IsWhole := by
  induction t generalizing d t' with
  | empty => cases ht; trivial
  | leaf => cases ht; split <;> trivial
  | cut | closed => exact h.elim
  | node l r hl hr =>
    simp only [Tree.del] at ht
    split at ht <;> obtain ⟨u, hu, ht⟩ := ok_bind.1 ht
    · have := hr h.2 hu
      rcases join_eq ht with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact ⟨h.1, this⟩
      · exact this
      · exact h.1
    · have := hl h.1 hu
      rcases join_eq ht with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact ⟨this, h.2⟩
      · exact h.2
      · exact this

theorem run_whole {α : Type} {p : Program α} {s s' : State H} {a : α} (h : s.tree.IsWhole)
    (hs : run c p s = .ok (a, s')) : s'.tree.IsWhole :=
  run_keeps (P := Tree.IsWhole) put_whole del_whole h hs

/-! ## The claims about local checks -/

theorem check_sound [DecidableEq H] {s : State H} {p : Program Unit} {witness : Tree H} {end_ : Checkpoint H}
    (h : s.tree.IsWhole) (hs : check c (s.checkpoint c) p witness = .ok end_) :
    (∃ s', run c p s = .ok ((), s') ∧ s'.tree.IsWhole ∧ s'.checkpoint c = end_) ∨
      Collision c (inputs c witness ++ inputs c s.tree) := by
  simp only [check] at hs
  split at hs
  case isFalse => cases hs
  case isTrue hr =>
    obtain ⟨⟨_, t⟩, ht, hs⟩ := ok_bind.1 hs
    cases hs
    refine (opens h hr.1 hr.2.1 hr.2.2).imp_left fun ho => ?_
    obtain ⟨s', hs, h'⟩ := run_shows (s := ⟨s.head, s.money, witness⟩) (w := s) ⟨rfl, rfl, ho⟩ ht
    refine ⟨s', hs, run_whole h hs, ?_⟩
    simp [State.checkpoint, h'.1, h'.2.1, h'.2.2.same]

theorem sound : Sound := by
  intro H _ c s steps
  induction steps generalizing s with
  | nil => intro end_ h hs; cases hs; exact .inl ⟨s, rfl, h, rfl⟩
  | cons step rest ih =>
    intro end_ h hs
    obtain ⟨at_, ha, hs⟩ := ok_bind.1 hs
    rcases check_sound h ha with ⟨t, ht, hw, rfl⟩ | hc
    · rcases ih t end_ hw hs with ⟨s', hr, h'⟩ | hc
      · refine .inl ⟨s', ?_, h'⟩
        simp only [List.map, replay, ht]
        exact hr
      · refine .inr (hc.mono fun x hx => ?_)
        simp [hashed, ht, hx]
    · refine .inr (hc.mono fun x hx => ?_)
      rcases List.mem_append.1 hx with hx | hx <;> simp [hashed, hx]

theorem shows_whole {t w : Tree H} (ht : t.IsWhole) (h : Shows c t w) : t = w := by
  induction t generalizing w with
  | empty | leaf => exact h.symm
  | cut | closed => exact ht.elim
  | node l r hl hr =>
    obtain ⟨_, _, rfl, h1, h2⟩ := h
    rw [hl ht.1 h1, hr ht.2 h2]

theorem whole_read {t : Tree H} (h : t.IsWhole) [DecidableEq H] : t.isRead c := by
  induction t with
  | empty | leaf => rfl
  | cut | closed => exact h.elim
  | node l r hl hr => simp [Tree.isRead, hl h.1, hr h.2]

theorem oneState : OneState := by
  intro H c s s' h h' hs
  classical
  simp only [State.checkpoint, Checkpoint.mk.injEq] at hs
  refine (opens h' (whole_read h) hs.2.2.1 hs.2.2.2).imp_left fun ho => ?_
  have := shows_whole h ho
  cases s; cases s'
  simp_all

end Deals
