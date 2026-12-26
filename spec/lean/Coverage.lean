import Soundness

namespace Deals
open Claims
variable {H : Type} {c : Hashing H}

/-- The way to this key is shown, and so is what kind of tree is beside it. -/
def Covers (c : Hashing H) : Tree H → Key → Nat → Prop
  | .cut _ _, _, _ => False
  | .node l r, k, d =>
    if bit (c.path k) d then Covers c r k (d + 1) ∧ ∀ h s, l ≠ .cut h s
    else Covers c l k (d + 1) ∧ ∀ h s, r ≠ .cut h s
  | _, _, _ => True

/-- No leaf that is closed, wherever it is, has the path of this key. -/
def Apart (c : Hashing H) : Tree H → Key → Prop
  | .node l r, k => Apart c l k ∧ Apart c r k
  | .closed p _ _, k => p ≠ c.path k
  | _, _ => True

/-- All is shown that has to do with this key. -/
def Clear (c : Hashing H) (t : Tree H) (k : Key) : Prop := Covers c t k 0 ∧ Apart c t k

theorem tip_covers {t : Tree H} {k : Key} {d : Nat} (h : IsTip t) : Covers c t k d := by
  cases t <;> first | exact h.elim | trivial

theorem covers_whole {t : Tree H} {k : Key} {d : Nat} (h : t.IsWhole) : Covers c t k d := by
  induction t generalizing d with
  | empty | leaf => trivial
  | cut | closed => exact h.elim
  | node l r hl hr =>
    simp only [Covers]
    split
    · exact ⟨hr h.2, by rintro _ _ rfl; exact h.1⟩
    · exact ⟨hl h.1, by rintro _ _ rfl; exact h.2⟩

theorem split_no_cut {one other t : Tree H} {p q n d : Nat} (ht : Tree.split one p other q n d = .ok t) :
    ∀ h s, t ≠ .cut h s := by
  rintro h s rfl
  cases n <;> simp only [Tree.split] at ht
  · cases ht
  · split at ht <;> first | cases ht | (obtain ⟨_, _, ht⟩ := ok_bind.1 ht; cases ht)

/-- Two leaves with their ways apart are as well shown as each of them was. -/
theorem split_covers {one other t : Tree H} {p q n d : Nat} {k : Key} (h1 : ∀ d, Covers c one k d)
    (h2 : ∀ d, Covers c other k d) (ht : Tree.split one p other q n d = .ok t) : Covers c t k d := by
  have n1 : ∀ h s, one ≠ .cut h s := by rintro _ _ rfl; exact h1 0
  have n2 : ∀ h s, other ≠ .cut h s := by rintro _ _ rfl; exact h2 0
  induction n generalizing d t with
  | zero => simp [Tree.split] at ht
  | succ n ih =>
    simp only [Tree.split] at ht
    split at ht
    · cases ht; simp only [Covers]; split <;> simp only [h1, h2, true_and] <;> assumption
    · cases ht; simp only [Covers]; split <;> simp only [h1, h2, true_and] <;> assumption
    all_goals
      obtain ⟨u, hu, ht⟩ := ok_bind.1 ht
      cases ht
      simp only [Covers]
      split
      · exact ⟨by first | exact ih hu | trivial, by first | exact split_no_cut hu | simp⟩
      · exact ⟨by first | exact ih hu | trivial, by first | exact split_no_cut hu | simp⟩

theorem split_apart {one other t : Tree H} {p q n d : Nat} {k : Key} (h1 : Apart c one k) (h2 : Apart c other k)
    (ht : Tree.split one p other q n d = .ok t) : Apart c t k := by
  induction n generalizing d t with
  | zero => simp [Tree.split] at ht
  | succ n ih =>
    simp only [Tree.split] at ht
    split at ht
    · cases ht; exact ⟨h1, h2⟩
    · cases ht; exact ⟨h2, h1⟩
    · obtain ⟨u, hu, ht⟩ := ok_bind.1 ht; cases ht; exact ⟨ih hu, trivial⟩
    · obtain ⟨u, hu, ht⟩ := ok_bind.1 ht; cases ht; exact ⟨trivial, ih hu⟩

theorem covers_get {t w : Tree H} {k : Key} {d : Nat} {v : Option Value} (h : Shows c t w) (hc : Covers c t k d)
    (ha : Apart c t k) (hw : w.get c k d = .ok v) : t.get c k d = .ok v := by
  induction t generalizing w d with
  | empty | leaf => cases h; exact hw
  | cut => exact hc.elim
  | closed =>
    obtain ⟨k', v', rfl, rfl, _, _⟩ := h
    have hp : c.path k' ≠ c.path k := ha
    have hk : k' ≠ k := fun h => hp (by rw [h])
    simp only [Tree.get, hk, hp, ite_false] at hw ⊢
    exact hw
  | node l r hl hr =>
    obtain ⟨_, _, rfl, h1, h2⟩ := h
    simp only [Tree.get, Covers] at hw hc ⊢
    split at hw <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] at hc ⊢
    · exact hr h2 hc.1 ha.2 hw
    · exact hl h1 hc.1 ha.1 hw

theorem put_no_cut {t t' : Tree H} {k : Key} {v : Value} {d : Nat} (ht : t.put c k v d = .ok t') :
    ∀ h s, t' ≠ .cut h s := by
  rintro h s rfl
  cases t <;> simp only [Tree.put] at ht
  case leaf | closed => split at ht; · cases ht
                        · exact split_no_cut ht _ _ rfl
  case node => split at ht <;> obtain ⟨_, _, ht⟩ := ok_bind.1 ht <;> cases ht
  all_goals cases ht

/-- Whether ways part has nothing to do with what is at their ends. -/
theorem split_goes {one one' other other' t : Tree H} {p q n d : Nat} (h : Tree.split one p other q n d = .ok t) :
    ∃ t', Tree.split one' p other' q n d = .ok t' := by
  induction n generalizing d t with
  | zero => simp [Tree.split] at h
  | succ n ih =>
    simp only [Tree.split] at h ⊢
    split at h
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    all_goals
      obtain ⟨u, hu, h⟩ := ok_bind.1 h
      obtain ⟨u', hu'⟩ := ih hu
      exact ⟨_, by rw [hu']; rfl⟩

theorem covers_put {t w w' : Tree H} {k : Key} {v : Value} {d : Nat} (h : Shows c t w) (hc : Covers c t k d)
    (ha : Apart c t k) (hw : w.put c k v d = .ok w') : ∃ t', t.put c k v d = .ok t' := by
  induction t generalizing w w' d with
  | empty => exact ⟨_, rfl⟩
  | leaf => cases h; exact ⟨_, hw⟩
  | cut => exact hc.elim
  | closed =>
    obtain ⟨k', v', rfl, rfl, _, _⟩ := h
    have hp : c.path k' ≠ c.path k := ha
    have hk : k' ≠ k := fun h => hp (by rw [h])
    simp only [Tree.put, hk, hp, ite_false] at hw ⊢
    exact split_goes hw
  | node l r hl hr =>
    obtain ⟨_, _, rfl, h1, h2⟩ := h
    simp only [Tree.put, Covers] at hw hc ⊢
    split at hw <;> obtain ⟨u, hu, _⟩ := ok_bind.1 hw <;>
      simp only [*, ite_true, ite_false, Bool.false_eq_true] at hc ⊢
    · obtain ⟨x, hx⟩ := hr h2 hc.1 ha.2 hu
      exact ⟨_, by rw [hx]; rfl⟩
    · obtain ⟨x, hx⟩ := hl h1 hc.1 ha.1 hu
      exact ⟨_, by rw [hx]; rfl⟩

theorem put_apart {t t' : Tree H} {k k' : Key} {v : Value} {d : Nat} (h : Apart c t k')
    (ht : t.put c k v d = .ok t') : Apart c t' k' := by
  induction t generalizing t' d with
  | empty => cases ht; trivial
  | cut => cases ht
  | leaf => simp only [Tree.put] at ht; split at ht; · cases ht; trivial
            · refine split_apart ?_ ?_ ht <;> trivial
  | closed => simp only [Tree.put] at ht; split at ht; · cases ht
              · refine split_apart ?_ h ht; trivial
  | node l r hl hr =>
    simp only [Tree.put] at ht
    split at ht <;> obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;> cases ht
    · exact ⟨h.1, hr h.2 hu⟩
    · exact ⟨hl h.1 hu, h.2⟩

theorem del_apart {t t' : Tree H} {k k' : Key} {d : Nat} (h : Apart c t k') (ht : t.del c k d = .ok t') :
    Apart c t' k' := by
  induction t generalizing t' d with
  | empty => cases ht; trivial
  | leaf => cases ht; split <;> trivial
  | cut => cases ht
  | closed => simp only [Tree.del] at ht; split at ht <;> cases ht; exact h
  | node l r hl hr =>
    simp only [Tree.del] at ht
    split at ht <;> obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;> rcases join_eq ht with h' | ⟨_, h', _⟩ | ⟨_, h', _⟩ <;> rw [h']
    · exact ⟨h.1, hr h.2 hu⟩
    · exact hr h.2 hu
    · exact h.1
    · exact ⟨hl h.1 hu, h.2⟩
    · exact h.2
    · exact hl h.1 hu

theorem put_covers {t t' : Tree H} {k k' : Key} {v : Value} {d : Nat} (hc : Covers c t k' d)
    (ht : t.put c k v d = .ok t') : Covers c t' k' d := by
  induction t generalizing t' d with
  | empty => cases ht; trivial
  | leaf => simp only [Tree.put] at ht; split at ht; · cases ht; trivial
            · refine covers_whole (split_whole ?_ ?_ ht) <;> trivial
  | closed => simp only [Tree.put] at ht; split at ht; · cases ht
              · refine split_covers ?_ ?_ ht <;> exact fun _ => tip_covers trivial
  | cut => exact hc.elim
  | node l r hl hr =>
    simp only [Tree.put] at ht
    split at ht <;> obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;> cases ht <;> simp only [Covers] at hc ⊢ <;> split at hc <;>
      rename_i hb <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true]
    · exact ⟨hr hc.1 hu, hc.2⟩
    · exact ⟨hc.1, put_no_cut hu⟩
    · exact ⟨hc.1, put_no_cut hu⟩
    · exact ⟨hl hc.1 hu, hc.2⟩

theorem del_no_cut {t t' : Tree H} {k : Key} {d : Nat} (ht : t.del c k d = .ok t') : ∀ h s, t' ≠ .cut h s := by
  rintro h s rfl
  cases t <;> simp only [Tree.del] at ht
  case leaf | closed => split at ht <;> cases ht
  case node =>
    split at ht <;> obtain ⟨_, _, ht⟩ := ok_bind.1 ht <;> rcases join_eq ht with h | ⟨_, h, h'⟩ | ⟨_, h, h'⟩ <;>
      first | (rw [← h] at h'; exact h'.elim) | cases h
  all_goals cases ht

theorem join_shown {l r : Tree H} (hl : ∀ h s, l ≠ .cut h s) (hr : ∀ h s, r ≠ .cut h s) : ∃ t, Tree.join l r = .ok t := by
  cases l <;> cases r <;> simp_all [Tree.join]

theorem covers_del {t : Tree H} {k : Key} {d : Nat} (hc : Covers c t k d) (ha : Apart c t k) :
    ∃ t', t.del c k d = .ok t' := by
  induction t generalizing d with
  | empty | leaf => exact ⟨_, rfl⟩
  | cut => exact hc.elim
  | closed p =>
    simp only [Tree.del, show p ≠ c.path k from ha, ite_false]
    exact ⟨_, rfl⟩
  | node l r hl hr =>
    simp only [Tree.del, Covers] at hc ⊢
    split at hc
    · obtain ⟨x, hx⟩ := hr hc.1 ha.2
      obtain ⟨y, hy⟩ := join_shown hc.2 (del_no_cut hx)
      exact ⟨y, by simp [*, bind, Except.bind]⟩
    · obtain ⟨x, hx⟩ := hl hc.1 ha.1
      obtain ⟨y, hy⟩ := join_shown (del_no_cut hx) hc.2
      exact ⟨y, by simp [*, bind, Except.bind]⟩

theorem del_covers {t t' : Tree H} {k k' : Key} {d : Nat} (hc : Covers c t k' d) (ht : t.del c k d = .ok t') :
    Covers c t' k' d := by
  induction t generalizing t' d with
  | empty => cases ht; trivial
  | leaf => cases ht; split <;> trivial
  | cut => exact hc.elim
  | closed => simp only [Tree.del] at ht; split at ht <;> cases ht; exact hc
  | node l r hl hr =>
    simp only [Tree.del] at ht
    split at ht <;> obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;> rcases join_eq ht with h | ⟨_, h, tip⟩ | ⟨_, h, tip⟩ <;> rw [h] <;>
      try exact tip_covers tip
    all_goals
      simp only [Covers] at hc ⊢
      split at hc <;> rename_i hb <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true]
    · exact ⟨hr hc.1 hu, hc.2⟩
    · exact ⟨hc.1, del_no_cut hu⟩
    · exact ⟨hc.1, del_no_cut hu⟩
    · exact ⟨hl hc.1 hu, hc.2⟩

theorem put_clear {t t' : Tree H} {k k' : Key} {v : Value} (h : Clear c t k') (ht : t.put c k v 0 = .ok t') :
    Clear c t' k' := ⟨put_covers h.1 ht, put_apart h.2 ht⟩

theorem del_clear {t t' : Tree H} {k k' : Key} (h : Clear c t k') (ht : t.del c k 0 = .ok t') : Clear c t' k' :=
  ⟨del_covers h.1 ht, del_apart h.2 ht⟩

/-- If the way to each key that a query touches is shown, the query can be answered, and all ways stay shown. -/
def ShownFor (c : Hashing H) (s : State H) (ks : List Key) : Prop := ∀ k ∈ ks, Clear c s.tree k

theorem covers_store {t w w' : Tree H} {k : Key} {old : Option Value} {v : Value} (h : Shows c t w)
    (hc : Clear c t k) (hw : store c w k old v = .ok w') : ∃ t', store c t k old v = .ok t' := by
  simp only [store] at hw ⊢
  split at hw
  · split at hw
    · exact ⟨t, by simp [*]⟩
    · obtain ⟨t', ht⟩ := covers_del hc.1 hc.2
      exact ⟨t', by simp [*]⟩
  · obtain ⟨t', ht⟩ := covers_put h hc.1 hc.2 hw
    exact ⟨t', by simp [*]⟩

theorem covers_change {s w w' : State H} {k : Key} {f : Value → Option Value} (h : s.Shows c w)
    (hc : Clear c s.tree k) (hw : change c w k f = .ok w') : ∃ s', change c s k f = .ok s' := by
  obtain ⟨old, v, t, ho, hk, hf, ht, rfl⟩ := change_eq.1 hw
  obtain ⟨t', ht'⟩ := covers_store h.2.2 hc ht
  exact ⟨_, change_eq.2 ⟨old, v, t', covers_get h.2.2 hc.1 hc.2 ho, hk, hf, ht', rfl⟩⟩

theorem covers_outOf {s w w' : State H} {p : Purse} {a : Place} (h : s.Shows c w)
    (hc : ∀ k ∈ (Query.touches.place a).toList, Clear c s.tree k) (hw : outOf c w p a = .ok w') :
    ∃ s', outOf c s p a = .ok s' := by
  cases a <;> simp only [outOf] at hw ⊢ <;>
    try exact covers_change h (hc _ (by simp [Query.touches.place])) hw
  · exact ⟨_, rfl⟩
  · rw [h.2.1]
    split at hw
    · exact ⟨_, rfl⟩
    · cases hw
  all_goals cases hw

theorem covers_into {s w w' : State H} {p : Purse} {a : Place} (h : s.Shows c w)
    (hc : ∀ k ∈ (Query.touches.place a).toList, Clear c s.tree k) (hw : into c w p a = .ok w') :
    ∃ s', into c s p a = .ok s' := by
  cases a <;> simp only [into] at hw ⊢ <;>
    try exact covers_change h (hc _ (by simp [Query.touches.place])) hw
  all_goals first | exact ⟨_, rfl⟩ | cases hw

theorem outOf_keeps {P : Tree H → Prop} (hput : ∀ {t t' k v}, P t → Tree.put c t k v 0 = .ok t' → P t')
    (hdel : ∀ {t t' k}, P t → Tree.del c t k 0 = .ok t' → P t') {s s' : State H} {p : Purse} {a : Place}
    (h : P s.tree) (hs : outOf c s p a = .ok s') : P s'.tree := by
  cases a <;> simp only [outOf] at hs <;> try exact change_keeps hput hdel h hs
  · cases hs; exact h
  · split at hs <;> cases hs; exact h
  all_goals cases hs

theorem covers_answer {s w w' : State H} {q : Query} {r : q.Answer} (h : s.Shows c w)
    (hc : ShownFor c s q.touches) (hw : answer c w q = .ok (r, w')) : ∃ s', answer c s q = .ok (r, s') := by
  suffices ∃ x, answer c s q = .ok x by
    obtain ⟨⟨b, s'⟩, hs⟩ := this
    obtain ⟨_, hx, _⟩ := answer_shows h hs
    rw [hw] at hx
    cases hx
    exact ⟨s', hs⟩
  cases q <;> simp only [answer] at hw ⊢
  case get k =>
    obtain ⟨old, ho, _⟩ := ok_bind.1 hw
    have hk := hc k (by simp [Query.touches])
    exact ⟨_, by rw [covers_get h.2.2 hk.1 hk.2 ho]; rfl⟩
  case sums | money | head | setHead => exact ⟨_, rfl⟩
  case tell k m =>
    have hk := hc k (by simp [Query.touches])
    obtain ⟨t, ht, _⟩ := ok_bind.1 hw
    simp only [tell] at ht ⊢
    obtain ⟨old, ho, ht⟩ := ok_bind.1 ht
    rw [covers_get h.2.2 hk.1 hk.2 ho]
    cases m with
    | some m =>
      obtain ⟨u, hu, _⟩ := ok_bind.1 ht
      obtain ⟨t', ht'⟩ := covers_store h.2.2 hk hu
      exact ⟨_, by simp only [bind, Except.bind, ht']; rfl⟩
    | none =>
      simp only at ht
      split at ht
      · obtain ⟨u, hu, _⟩ := ok_bind.1 ht
        obtain ⟨t', ht'⟩ := covers_store h.2.2 hk hu
        exact ⟨_, by simp only [bind, Except.bind, *]; rfl⟩
      · cases ht
  case move a b p =>
    split at hw
    · exact ⟨_, by simp only [*, ite_true]; rfl⟩
    · obtain ⟨u, hu, hw⟩ := ok_bind.1 hw
      obtain ⟨x, hx, _⟩ := ok_bind.1 hw
      have hab : ∀ k, (k ∈ (Query.touches.place a).toList ∨ k ∈ (Query.touches.place b).toList) → Clear c s.tree k :=
        fun k hk => hc k (by simpa only [Query.touches, List.mem_append] using hk)
      obtain ⟨s1, h1⟩ := covers_outOf h (fun k hk => hab k (.inl hk)) hu
      obtain ⟨_, hy, hs1⟩ := outOf_shows h h1
      rw [hu] at hy
      cases hy
      obtain ⟨s2, h2⟩ := covers_into hs1 (fun k hk =>
        outOf_keeps (P := fun t => Clear c t k) put_clear del_clear (hab k (.inr hk)) h1) hx
      exact ⟨_, by simp only [*, ite_false, bind, Except.bind]; rfl⟩

theorem covers_run {α : Type} {p : Program α} {s w w' : State H} {a : α} (h : s.Shows c w)
    (hc : ShownFor c s (touched c p w)) (hw : run c p w = .ok (a, w')) : ∃ s', run c p s = .ok (a, s') := by
  induction p generalizing s w with
  | done => cases hw; exact ⟨s, rfl⟩
  | refuse => cases hw
  | ask q next ih =>
    simp only [run] at hw ⊢
    obtain ⟨⟨b, t⟩, ht, hw⟩ := ok_bind.1 hw
    simp only [touched, ht] at hc
    obtain ⟨u, hu⟩ := covers_answer h (fun k hk => hc k (List.mem_append_left _ hk)) ht
    obtain ⟨_, hx, hs⟩ := answer_shows h hu
    rw [ht] at hx
    cases hx
    obtain ⟨s', hs'⟩ := ih b hs (fun k hk =>
      answer_keeps (P := fun t => Clear c t k) put_clear del_clear (hc k (List.mem_append_right _ hk)) hu) hw
    exact ⟨s', by rw [hu]; exact hs'⟩

end Deals
