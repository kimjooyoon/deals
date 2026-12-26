import Claims

namespace Deals
open Claims
variable {H : Type} {c : Hashing H}

theorem ok_bind {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-! ## A tree with branches cut off, and the whole one -/

def Shows (c : Hashing H) : Tree H → Tree H → Prop
  | .empty, t => t = .empty
  | .leaf k v, t => t = .leaf k v
  | .node l r, t => ∃ l' r', t = .node l' r' ∧ Shows c l l' ∧ Shows c r r'
  | .cut h s, t => h = t.hash c ∧ s = t.sums ∧ t ≠ .empty
  | .closed p x s, t => ∃ k v, t = .leaf k v ∧ p = c.path k ∧ x = c.hash (.content k v) ∧ s = v.sums

theorem Shows.same {t w : Tree H} (h : Shows c t w) : t.hash c = w.hash c ∧ t.sums = w.sums := by
  induction t generalizing w with
  | empty | leaf => simp_all [Shows]
  | cut => simp_all [Shows, Tree.hash, Tree.sums]
  | closed => obtain ⟨k, v, rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | node l r hl hr =>
    obtain ⟨l', r', rfl, h1, h2⟩ := h
    simp [Tree.hash, Tree.sums, hl h1, hr h2]

theorem _root_.Deals.Claims.Collision.mono {few many : List (Input H)} (h : Collision c few) (hm : ∀ x ∈ few, x ∈ many) :
    Collision c many :=
  let ⟨a, ha, b, hb, h⟩ := h
  ⟨a, hm a ha, b, hm b hb, h⟩

/-- What the root of a tree is the hash of. -/
def top (c : Hashing H) : Tree H → Input H
  | .empty | .cut _ _ => .nothing
  | .leaf k v => .leaf (c.path k) (c.hash (.content k v))
  | .closed p x _ => .leaf p x
  | .node l r => .node (l.hash c) l.sums (r.hash c) r.sums

theorem tops (c : Hashing H) {t : Tree H} (h : t.IsWhole) : t.hash c = c.hash (top c t) := by
  cases t <;> first | rfl | exact h.elim

theorem top_in (c : Hashing H) (t : Tree H) : top c t ∈ inputs c t := by cases t <;> simp [top, inputs]

theorem collide {a w : Tree H} (hw : w.hash c = c.hash (top c w)) (h : c.hash (top c a) = w.hash c)
    (hn : top c a ≠ top c w) : Collision c (inputs c a ++ inputs c w) :=
  ⟨_, List.mem_append_left _ (top_in c a), _, List.mem_append_right _ (top_in c w), hn, h.trans hw⟩

theorem left_in {l r l' r' : Tree H} :
    ∀ x ∈ inputs c l ++ inputs c l', x ∈ inputs c (.node l r) ++ inputs c (.node l' r') := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx <;> simp [inputs, hx]

theorem right_in {l r l' r' : Tree H} :
    ∀ x ∈ inputs c r ++ inputs c r', x ∈ inputs c (.node l r) ++ inputs c (.node l' r') := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx <;> simp [inputs, hx]

/-- What has the root of a whole tree shows that tree, or two of the inputs of the two trees have one hash. -/
theorem opens [DecidableEq H] {t w : Tree H} (hw : w.IsWhole) (hr : t.isRead c) (hh : t.hash c = w.hash c)
    (hs : t.sums = w.sums) : Shows c t w ∨ Collision c (inputs c t ++ inputs c w) := by
  induction t generalizing w with
  | cut h s =>
    refine .inl ⟨hh, hs, ?_⟩
    rintro rfl
    simp_all [Tree.isRead, Tree.hash]
  | empty =>
    cases w with
    | empty => exact .inl rfl
    | cut | closed => exact hw.elim
    | leaf | node => exact .inr (collide (tops c hw) hh (by simp [top]))
  | leaf k v =>
    cases w with
    | leaf k' v' =>
      by_cases h : (Input.leaf (c.path k) (c.hash (.content k v)) : Input H) = .leaf (c.path k') (c.hash (.content k' v'))
      · by_cases h' : (Input.content k v : Input H) = .content k' v'
        · cases h'; exact .inl rfl
        · injection h with _ h
          exact .inr ⟨.content k v, by simp [inputs], .content k' v', by simp [inputs], h', h⟩
      · exact .inr (collide (tops c hw) hh h)
    | cut | closed => exact hw.elim
    | empty | node => exact .inr (collide (tops c hw) hh (by simp [top]))
  | closed p x s =>
    cases w with
    | leaf k v =>
      by_cases h : (Input.leaf p x : Input H) = .leaf (c.path k) (c.hash (.content k v))
      · injection h with h1 h2
        exact .inl ⟨k, v, rfl, h1, h2, hs⟩
      · exact .inr (collide (tops c hw) hh h)
    | cut | closed => exact hw.elim
    | empty | node => exact .inr (collide (tops c hw) hh (by simp [top]))
  | node l r hl hr' =>
    cases w with
    | node l' r' =>
      by_cases h : (Input.node (l.hash c) l.sums (r.hash c) r.sums) = .node (l'.hash c) l'.sums (r'.hash c) r'.sums
      · injection h with h1 h2 h3 h4
        simp only [Tree.isRead, Bool.and_eq_true] at hr
        rcases hl hw.1 hr.1 h1 h2 with a | a
        · rcases hr' hw.2 hr.2 h3 h4 with b | b
          · exact .inl ⟨_, _, rfl, a, b⟩
          · exact .inr (b.mono right_in)
        · exact .inr (a.mono left_in)
      · exact .inr (collide (tops c hw) hh h)
    | cut | closed => exact hw.elim
    | empty | leaf => exact .inr (collide (tops c hw) hh (by simp [top]))

theorem Shows.get {t w : Tree H} {k : Key} {d : Nat} {v : Option Value} (h : Shows c t w)
    (ht : t.get c k d = .ok v) : w.get c k d = .ok v := by
  induction t generalizing w d with
  | empty | leaf => cases h; exact ht
  | cut => simp [Tree.get] at ht
  | closed =>
    obtain ⟨k', v', rfl, rfl, _, _⟩ := h
    simp only [Tree.get] at ht ⊢
    split at ht
    · cases ht
    · rename_i hp
      have hk : k' ≠ k := fun h => hp (by rw [h])
      simp only [hk, hp, ite_false]
      exact ht
  | node l r hl hr =>
    obtain ⟨l', r', rfl, h1, h2⟩ := h
    simp only [Tree.get] at ht ⊢
    split at ht <;> simp_all

theorem Shows.refl {t : Tree H} (h : t.IsWhole) : Shows c t t := by
  induction t with
  | empty | leaf => rfl
  | cut | closed => exact h.elim
  | node l r hl hr => exact ⟨_, _, rfl, hl h.1, hr h.2⟩

theorem split_whole {one other t : Tree H} {p q n d : Nat} (h1 : one.IsWhole) (h2 : other.IsWhole)
    (h : Tree.split one p other q n d = .ok t) : t.IsWhole := by
  induction n generalizing d t with
  | zero => simp [Tree.split] at h
  | succ n ih =>
    simp only [Tree.split] at h
    split at h
    · cases h; exact ⟨h1, h2⟩
    · cases h; exact ⟨h2, h1⟩
    all_goals
      obtain ⟨u, hu, h⟩ := ok_bind.1 h
      cases h
      simp [Tree.IsWhole, ih hu]

theorem Shows.split {one one' other other' t : Tree H} {p q n d : Nat} (h1 : Shows c one one')
    (h2 : Shows c other other') (h : Tree.split one p other q n d = .ok t) :
    ∃ t', Tree.split one' p other' q n d = .ok t' ∧ Shows c t t' := by
  induction n generalizing d t with
  | zero => simp [Tree.split] at h
  | succ n ih =>
    simp only [Tree.split] at h ⊢
    split at h
    · cases h; exact ⟨_, rfl, _, _, rfl, h1, h2⟩
    · cases h; exact ⟨_, rfl, _, _, rfl, h2, h1⟩
    · obtain ⟨u, hu, h⟩ := ok_bind.1 h
      cases h
      obtain ⟨u', hu', hs⟩ := ih hu
      exact ⟨_, by rw [hu']; rfl, _, _, rfl, hs, rfl⟩
    · obtain ⟨u, hu, h⟩ := ok_bind.1 h
      cases h
      obtain ⟨u', hu', hs⟩ := ih hu
      exact ⟨_, by rw [hu']; rfl, _, _, rfl, rfl, hs⟩

theorem Shows.put {t t' w : Tree H} {k : Key} {v : Value} {d : Nat} (h : Shows c t w)
    (ht : t.put c k v d = .ok t') : ∃ w', w.put c k v d = .ok w' ∧ Shows c t' w' := by
  induction t generalizing w d t' with
  | empty => cases h; cases ht; exact ⟨_, rfl, rfl⟩
  | leaf k' v' =>
    cases h
    refine ⟨_, ht, Shows.refl ?_⟩
    simp only [Tree.put] at ht
    split at ht
    · cases ht; trivial
    · refine split_whole ?_ ?_ ht <;> trivial
  | cut => simp [Tree.put] at ht
  | closed =>
    obtain ⟨k', v', rfl, rfl, rfl, rfl⟩ := h
    simp only [Tree.put] at ht ⊢
    split at ht
    · cases ht
    · rename_i hp
      have hk : k' ≠ k := fun h => hp (by rw [h])
      simp only [hk, ite_false]
      refine Shows.split (one := .leaf k v) ?_ ?_ ht
      · rfl
      · exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | node l r hl hr =>
    obtain ⟨l', r', rfl, h1, h2⟩ := h
    simp only [Tree.put] at ht ⊢
    split at ht
    · obtain ⟨u, hu, ht⟩ := ok_bind.1 ht
      cases ht
      obtain ⟨w', hw, hs⟩ := hr h2 hu
      exact ⟨_, by simp [*, bind, Except.bind], _, _, rfl, h1, hs⟩
    · obtain ⟨u, hu, ht⟩ := ok_bind.1 ht
      cases ht
      obtain ⟨w', hw, hs⟩ := hl h1 hu
      exact ⟨_, by simp [*, bind, Except.bind], _, _, rfl, hs, h2⟩

theorem Shows.join {l r l' r' t : Tree H} (hl : Shows c l l') (hr : Shows c r r') (h : Tree.join l r = .ok t) :
    ∃ w, Tree.join l' r' = .ok w ∧ Shows c t w := by
  cases l <;> cases r <;> cases l' <;> cases r' <;> simp_all [Tree.join, Shows, and_assoc] <;>
    (subst h; simp_all [Shows, and_assoc])

theorem Shows.del {t t' w : Tree H} {k : Key} {d : Nat} (h : Shows c t w) (ht : t.del c k d = .ok t') :
    ∃ w', w.del c k d = .ok w' ∧ Shows c t' w' := by
  induction t generalizing w d t' with
  | empty => cases h; cases ht; exact ⟨_, rfl, rfl⟩
  | leaf k' v' =>
    cases h; cases ht
    refine ⟨_, rfl, ?_⟩
    split <;> rfl
  | cut => simp [Tree.del] at ht
  | closed =>
    obtain ⟨k', v', rfl, rfl, rfl, rfl⟩ := h
    simp only [Tree.del] at ht ⊢
    split at ht
    · cases ht
    · rename_i hp
      have hk : k' ≠ k := fun h => hp (by rw [h])
      cases ht
      exact ⟨_, rfl, by simp only [hk, ite_false]; exact ⟨_, _, rfl, rfl, rfl, rfl⟩⟩
  | node l r hl hr =>
    obtain ⟨l', r', rfl, h1, h2⟩ := h
    simp only [Tree.del] at ht ⊢
    split at ht
    · obtain ⟨u, hu, ht⟩ := ok_bind.1 ht
      obtain ⟨w', hw, hs⟩ := hr h2 hu
      obtain ⟨x, hx, hs⟩ := h1.join hs ht
      exact ⟨x, by simp [*, bind, Except.bind], hs⟩
    · obtain ⟨u, hu, ht⟩ := ok_bind.1 ht
      obtain ⟨w', hw, hs⟩ := hl h1 hu
      obtain ⟨x, hx, hs⟩ := hs.join h2 ht
      exact ⟨x, by simp [*, bind, Except.bind], hs⟩

/-! ## A state of which only a part is shown -/

def State.Shows (c : Hashing H) (s w : State H) : Prop :=
  s.head = w.head ∧ s.money = w.money ∧ Deals.Shows c s.tree w.tree

theorem store_shows {t t' w : Tree H} {k : Key} {old : Option Value} {v : Value} (h : Shows c t w)
    (ht : store c t k old v = .ok t') : ∃ w', store c w k old v = .ok w' ∧ Shows c t' w' := by
  simp only [store] at ht ⊢
  split at ht
  · split at ht
    · cases ht; exact ⟨w, by simp [*], h⟩
    · obtain ⟨w', hw, hs⟩ := h.del ht
      exact ⟨w', by simp [*], hs⟩
  · obtain ⟨w', hw, hs⟩ := h.put ht
    exact ⟨w', by simp [*], hs⟩

theorem change_eq {s s' : State H} {k : Key} {f : Value → Option Value} : change c s k f = .ok s' ↔
    ∃ old v t, s.tree.get c k 0 = .ok old ∧ ((∃ who, k = .person who) ∨ old ≠ none) ∧ f (old.getD nobody) = some v ∧
      store c s.tree k old v = .ok t ∧ s' = { s with tree := t } := by
  unfold change
  constructor
  · intro h
    obtain ⟨old, ho, h⟩ := ok_bind.1 h
    split at h
    · split at h
      · obtain ⟨t, ht, h⟩ := ok_bind.1 h
        cases h
        exact ⟨_, _, t, ho, .inl ⟨_, rfl⟩, by assumption, ht, rfl⟩
      · cases h
    · split at h
      · obtain ⟨t, ht, h⟩ := ok_bind.1 h
        cases h
        exact ⟨_, _, t, ho, .inr (by simp), by assumption, ht, rfl⟩
      · cases h
    · cases h
  · rintro ⟨old, v, t, ho, hk, hf, ht, rfl⟩
    rw [ho]
    simp only [bind, Except.bind]
    rcases hk with ⟨who, rfl⟩ | hk
    · simp [hf, ht, pure, Except.pure]
    · cases old with
      | none => exact absurd rfl hk
      | some o =>
        simp only [Option.getD_some] at hf
        cases k <;> simp [hf, ht, pure, Except.pure]

theorem change_shows {s s' w : State H} {k : Key} {f : Value → Option Value} (h : s.Shows c w)
    (hs : change c s k f = .ok s') : ∃ w', change c w k f = .ok w' ∧ s'.Shows c w' := by
  obtain ⟨old, v, t, ho, hk, hf, ht, rfl⟩ := change_eq.1 hs
  obtain ⟨w', hw, hs⟩ := store_shows h.2.2 ht
  exact ⟨_, change_eq.2 ⟨old, v, w', h.2.2.get ho, hk, hf, hw, rfl⟩, h.1, h.2.1, hs⟩

theorem outOf_shows {s s' w : State H} {p : Purse} {a : Place} (h : s.Shows c w) (hs : outOf c s p a = .ok s') :
    ∃ w', outOf c w p a = .ok w' ∧ s'.Shows c w' := by
  obtain ⟨h1, h2, h3⟩ := h
  cases a <;> simp only [outOf] at hs ⊢ <;> try exact change_shows ⟨h1, h2, h3⟩ hs
  · cases hs; exact ⟨_, rfl, h1, by simp [h2], h3⟩
  · rw [← h2]
    split at hs
    · cases hs; exact ⟨_, rfl, h1, by simp [h2], h3⟩
    · cases hs
  all_goals cases hs

theorem into_shows {s s' w : State H} {p : Purse} {a : Place} (h : s.Shows c w) (hs : into c s p a = .ok s') :
    ∃ w', into c w p a = .ok w' ∧ s'.Shows c w' := by
  obtain ⟨h1, h2, h3⟩ := h
  cases a <;> simp only [into] at hs ⊢ <;> try exact change_shows ⟨h1, h2, h3⟩ hs
  all_goals cases hs; try exact ⟨_, rfl, h1, by simp [h2], h3⟩

theorem tell_shows {s s' w : State H} {k : Key} {m : Option About} (h : s.Shows c w) (hs : tell c s k m = .ok s') :
    ∃ w', tell c w k m = .ok w' ∧ s'.Shows c w' := by
  simp only [tell] at hs ⊢
  obtain ⟨old, ho, hs⟩ := ok_bind.1 hs
  rw [h.2.2.get ho]
  cases m with
  | some m =>
    obtain ⟨t, ht, hs⟩ := ok_bind.1 hs
    cases hs
    obtain ⟨w', hw, hs⟩ := store_shows h.2.2 ht
    exact ⟨{ w with tree := w' }, by simp only [bind, Except.bind, hw]; rfl, h.1, h.2.1, hs⟩
  | none =>
    simp only at hs
    split at hs
    · obtain ⟨t, ht, hs⟩ := ok_bind.1 hs
      cases hs
      obtain ⟨w', hw, hs⟩ := store_shows h.2.2 ht
      exact ⟨{ w with tree := w' }, by simp only [bind, Except.bind, *]; rfl, h.1, h.2.1, hs⟩
    · cases hs

theorem answer_shows {s s' w : State H} {q : Query} {a : q.Answer} (h : s.Shows c w) (hs : answer c s q = .ok (a, s')) :
    ∃ w', answer c w q = .ok (a, w') ∧ s'.Shows c w' := by
  cases q <;> simp only [answer] at hs ⊢
  case get k =>
    obtain ⟨old, ho, hs⟩ := ok_bind.1 hs
    cases hs
    exact ⟨w, by rw [h.2.2.get ho]; rfl, h⟩
  case sums => cases hs; exact ⟨w, by rw [h.2.2.same.2], h⟩
  case money => cases hs; exact ⟨w, by rw [h.2.1], h⟩
  case head => cases hs; exact ⟨w, by rw [h.1], h⟩
  case setHead => cases hs; exact ⟨_, rfl, rfl, h.2⟩
  case tell =>
    obtain ⟨t, ht, hs⟩ := ok_bind.1 hs
    cases hs
    obtain ⟨w', hw, hs⟩ := tell_shows h ht
    exact ⟨w', by rw [hw]; rfl, hs⟩
  case move =>
    split at hs
    · cases hs; exact ⟨w, by simp [*]; rfl, h⟩
    · obtain ⟨u, hu, hs⟩ := ok_bind.1 hs
      obtain ⟨t, ht, hs⟩ := ok_bind.1 hs
      cases hs
      obtain ⟨w1, hw1, h1⟩ := outOf_shows h hu
      obtain ⟨w2, hw2, h2⟩ := into_shows h1 ht
      exact ⟨w2, by simp [*, bind, Except.bind]; rfl, h2⟩

/-- What a program does with the part that is shown, it does with all of it. -/
theorem run_shows {α : Type} {p : Program α} {s s' w : State H} {a : α} (h : s.Shows c w)
    (hs : run c p s = .ok (a, s')) : ∃ w', run c p w = .ok (a, w') ∧ s'.Shows c w' := by
  induction p generalizing s w with
  | done => cases hs; exact ⟨w, rfl, h⟩
  | refuse => cases hs
  | ask q next ih =>
    simp only [run] at hs ⊢
    obtain ⟨⟨b, t⟩, ht, hs⟩ := ok_bind.1 hs
    obtain ⟨u, hu, h⟩ := answer_shows h ht
    obtain ⟨w', hw, h⟩ := ih b h hs
    exact ⟨w', by rw [hu]; exact hw, h⟩

end Deals
