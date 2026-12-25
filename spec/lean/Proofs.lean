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

/-! ## Where the leaves are -/

/-- Every leaf is where the path of its key leads. -/
def Placed (c : Hashing H) : Tree H → Nat → Prop
  | .node l r, d =>
    (∀ e ∈ l.leaves, bit (c.path e.1) d = false) ∧ (∀ e ∈ r.leaves, bit (c.path e.1) d = true) ∧
      Placed c l (d + 1) ∧ Placed c r (d + 1)
  | _, _ => True

theorem tip_placed {t : Tree H} {d : Nat} (h : IsTip t) : Placed c t d := by
  cases t <;> first | exact h.elim | trivial

theorem split_leaves {one other t : Tree H} {p q n d : Nat} (h1 : ∀ e ∈ one.leaves, c.path e.1 = p)
    (h2 : ∀ e ∈ other.leaves, c.path e.1 = q) (t1 : IsTip one) (t2 : IsTip other)
    (h : Tree.split one p other q n d = .ok t) :
    (∀ e ∈ t.leaves, e ∈ one.leaves ∨ e ∈ other.leaves) ∧ Placed c t d := by
  induction n generalizing d t with
  | zero => simp [Tree.split] at h
  | succ n ih =>
    simp only [Tree.split] at h
    split at h
    · cases h
      exact ⟨by simp [Tree.leaves], fun e he => by rw [h1 e he]; assumption, fun e he => by rw [h2 e he]; assumption,
        tip_placed t1, tip_placed t2⟩
    · cases h
      exact ⟨by simp [Tree.leaves, or_comm], fun e he => by rw [h2 e he]; assumption,
        fun e he => by rw [h1 e he]; assumption, tip_placed t2, tip_placed t1⟩
    all_goals
      obtain ⟨u, hu, h⟩ := ok_bind.1 h
      cases h
      obtain ⟨hs, hp⟩ := ih hu
      refine ⟨by simpa [Tree.leaves] using hs, ?_⟩
      simp only [Placed, hp, Tree.leaves, List.not_mem_nil, false_implies, implies_true, true_and, and_true]
      intro e he
      rcases hs e he with h | h
      · rw [h1 e h]; assumption
      · rw [h2 e h]; assumption

theorem beside_leaf {other t : Tree H} {k : Key} {v : Value} {q n d : Nat} (tip : IsTip other)
    (ho : ∀ e ∈ other.leaves, c.path e.1 = q) (h : Tree.split (.leaf k v) (c.path k) other q n d = .ok t) :
    (∀ e ∈ t.leaves, e.1 = k ∨ e ∈ other.leaves) ∧ Placed c t d :=
  (split_leaves (one := .leaf k v) (by simp [Tree.leaves]) ho trivial tip h).imp_left fun hs e he =>
    (hs e he).imp_left fun h => by simp_all [Tree.leaves]

theorem put_leaves {t t' : Tree H} {k : Key} {v : Value} {d : Nat} (ht : t.put c k v d = .ok t') :
    ∀ e ∈ t'.leaves, e.1 = k ∨ e ∈ t.leaves := by
  induction t generalizing t' d with
  | empty => cases ht; simp [Tree.leaves]
  | cut => cases ht
  | leaf k' v' =>
    simp only [Tree.put] at ht
    split at ht
    · cases ht; simp [Tree.leaves]
    · intro e he
      exact ((beside_leaf (other := .leaf k' v') trivial (by simp [Tree.leaves]) ht).1 e he)
  | closed p x s =>
    simp only [Tree.put] at ht
    split at ht
    · cases ht
    · intro e he
      exact ((beside_leaf (other := .closed p x s) trivial (by simp [Tree.leaves]) ht).1 e he)
  | node l r hl hr =>
    simp only [Tree.put] at ht
    split at ht <;> obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;> cases ht <;> intro e he <;>
      simp only [Tree.leaves, List.mem_append] at he ⊢
    · rcases he with he | he
      · exact .inr (.inl he)
      · exact (hr hu e he).imp_right .inr
    · rcases he with he | he
      · exact (hl hu e he).imp_right .inl
      · exact .inr (.inr he)

theorem side_put {t t' : Tree H} {k : Key} {v : Value} {d e : Nat} {b : Bool} (ht : t.put c k v e = .ok t')
    (hk : bit (c.path k) d = b) (h : ∀ e ∈ t.leaves, bit (c.path e.1) d = b) :
    ∀ e ∈ t'.leaves, bit (c.path e.1) d = b := by
  intro e he
  rcases put_leaves ht e he with h' | h'
  · rw [h', hk]
  · exact h e h'

theorem put_placed {t t' : Tree H} {k : Key} {v : Value} {d : Nat} (h : Placed c t d) (ht : t.put c k v d = .ok t') :
    Placed c t' d := by
  induction t generalizing t' d with
  | empty => cases ht; trivial
  | cut => cases ht
  | leaf => simp only [Tree.put] at ht; split at ht; · cases ht; trivial
            · refine (beside_leaf ?_ ?_ ht).2 <;> simp [Tree.leaves, IsTip]
  | closed => simp only [Tree.put] at ht; split at ht; · cases ht
              · refine (beside_leaf ?_ ?_ ht).2 <;> simp [Tree.leaves, IsTip]
  | node l r hl hr =>
    simp only [Tree.put] at ht
    split at ht <;> obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;> cases ht
    · exact ⟨h.1, side_put hu (by assumption) h.2.1, h.2.2.1, hr h.2.2.2 hu⟩
    · exact ⟨side_put hu (by simp_all) h.1, h.2.1, hl h.2.2.1 hu, h.2.2.2⟩

theorem del_leaves {t t' : Tree H} {k : Key} {d : Nat} (ht : t.del c k d = .ok t') : ∀ e ∈ t'.leaves, e ∈ t.leaves := by
  induction t generalizing t' d with
  | empty => cases ht; simp
  | cut => cases ht
  | leaf => cases ht; split <;> simp [Tree.leaves]
  | closed => simp only [Tree.del] at ht; split at ht <;> cases ht; simp
  | node l r hl hr =>
    simp only [Tree.del] at ht
    split at ht <;> obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;> intro e he <;> simp only [Tree.leaves, List.mem_append]
    · have := hr hu e
      rcases join_eq ht with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · simp only [Tree.leaves, List.mem_append] at he
        exact he.imp_right this
      · exact .inr (this he)
      · exact .inl he
    · have := hl hu e
      rcases join_eq ht with rfl | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · simp only [Tree.leaves, List.mem_append] at he
        exact he.imp_left this
      · exact .inr he
      · exact .inl (this he)

theorem del_placed {t t' : Tree H} {k : Key} {d : Nat} (h : Placed c t d) (ht : t.del c k d = .ok t') :
    Placed c t' d := by
  induction t generalizing t' d with
  | empty => cases ht; trivial
  | cut => cases ht
  | leaf => cases ht; split <;> trivial
  | closed => simp only [Tree.del] at ht; split at ht <;> cases ht; trivial
  | node l r hl hr =>
    simp only [Tree.del] at ht
    split at ht <;> obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;>
      rcases join_eq ht with h' | ⟨_, h', tip⟩ | ⟨_, h', tip⟩ <;> rw [h'] <;> try exact tip_placed tip
    · exact ⟨h.1, fun e he => h.2.1 e (del_leaves hu e he), h.2.2.1, hr h.2.2.2 hu⟩
    · exact ⟨fun e he => h.1 e (del_leaves hu e he), h.2.1, hl h.2.2.1 hu, h.2.2.2⟩

/-- No way is longer than a path. -/
def Low : Tree H → Nat → Prop
  | .node l r, d => d < 256 ∧ Low l (d + 1) ∧ Low r (d + 1)
  | _, _ => True

theorem tip_low {t : Tree H} {d : Nat} (h : IsTip t) : Low t d := by
  cases t <;> first | exact h.elim | trivial

theorem split_low {one other t : Tree H} {p q n d : Nat} (h1 : IsTip one) (h2 : IsTip other) (hn : n ≤ 256 - d)
    (h : Tree.split one p other q n d = .ok t) : Low t d := by
  induction n generalizing d t with
  | zero => simp [Tree.split] at h
  | succ n ih =>
    simp only [Tree.split] at h
    split at h
    · cases h; exact ⟨by omega, tip_low h1, tip_low h2⟩
    · cases h; exact ⟨by omega, tip_low h2, tip_low h1⟩
    · obtain ⟨u, hu, h⟩ := ok_bind.1 h; cases h; exact ⟨by omega, ih (by omega) hu, trivial⟩
    · obtain ⟨u, hu, h⟩ := ok_bind.1 h; cases h; exact ⟨by omega, trivial, ih (by omega) hu⟩

theorem put_low {t t' : Tree H} {k : Key} {v : Value} {d : Nat} (h : Low t d) (ht : t.put c k v d = .ok t') : Low t' d := by
  induction t generalizing t' d with
  | empty => cases ht; trivial
  | cut => cases ht
  | leaf => simp only [Tree.put] at ht; split at ht; · cases ht; trivial
            · refine split_low ?_ ?_ (Nat.le_refl _) ht <;> trivial
  | closed => simp only [Tree.put] at ht; split at ht; · cases ht
              · refine split_low ?_ ?_ (Nat.le_refl _) ht <;> trivial
  | node l r hl hr =>
    simp only [Tree.put] at ht
    split at ht <;> obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;> cases ht
    · exact ⟨h.1, h.2.1, hr h.2.2 hu⟩
    · exact ⟨h.1, hl h.2.1 hu, h.2.2⟩

theorem del_low {t t' : Tree H} {k : Key} {d : Nat} (h : Low t d) (ht : t.del c k d = .ok t') : Low t' d := by
  induction t generalizing t' d with
  | empty => cases ht; trivial
  | cut => cases ht
  | leaf => cases ht; split <;> trivial
  | closed => simp only [Tree.del] at ht; split at ht <;> cases ht; trivial
  | node l r hl hr =>
    simp only [Tree.del] at ht
    split at ht <;> obtain ⟨u, hu, ht⟩ := ok_bind.1 ht <;>
      rcases join_eq ht with h' | ⟨_, h', tip⟩ | ⟨_, h', tip⟩ <;> rw [h'] <;> try exact tip_low tip
    · exact ⟨h.1, h.2.1, hr h.2.2 hu⟩
    · exact ⟨h.1, hl h.2.1 hu, h.2.2⟩

theorem stays_whole {steps : List (Program Unit)} {s : State H} (h : replay c {} steps = .ok s) : s.tree.IsWhole :=
  have start : (Tree.empty : Tree H).IsWhole := trivial
  replay_keeps (s := {}) (P := Tree.IsWhole) put_whole del_whole start h

theorem stays_placed {steps : List (Program Unit)} {s : State H} (h : replay c {} steps = .ok s) : Placed c s.tree 0 :=
  have start : Placed c (Tree.empty : Tree H) 0 := trivial
  replay_keeps (s := {}) (P := fun t => Placed c t 0) put_placed del_placed start h

theorem stays_low {steps : List (Program Unit)} {s : State H} (h : replay c {} steps = .ok s) : Low s.tree 0 :=
  have start : Low (Tree.empty : Tree H) 0 := trivial
  replay_keeps (s := {}) (P := fun t => Low t 0) put_low del_low start h

/-! ## The witness that is made from the whole tree -/

theorem show_no_cut {t : Tree H} {ks : List Key} {d : Nat} (h : t.IsWhole) : ∀ x s, t.show_ c ks d ≠ .cut x s := by
  intro x s
  cases t <;> simp only [Tree.show_] <;> first | exact h.elim | (split <;> simp) | simp

theorem show_shows {t : Tree H} {ks : List Key} {d : Nat} (h : t.IsWhole) : Shows c (t.show_ c ks d) t := by
  induction t generalizing ks d with
  | empty => rfl
  | leaf => simp only [Tree.show_]; split; · rfl
            · exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | cut | closed => exact h.elim
  | node l r hl hr =>
    simp only [Tree.show_]
    refine ⟨l, r, rfl, ?_, ?_⟩
    · split
      · cases l <;> simp [Shows]
      · exact hl h.1
    · split
      · cases r <;> simp [Shows]
      · exact hr h.2

theorem show_covers {t : Tree H} {ks : List Key} {k : Key} {d : Nat} (h : t.IsWhole) (hk : k ∈ ks) :
    Covers c (t.show_ c ks d) k d := by
  induction t generalizing ks d with
  | empty => trivial
  | leaf => simp only [Tree.show_]; split <;> trivial
  | cut | closed => exact h.elim
  | node l r hl hr =>
    simp only [Tree.show_, Covers]
    by_cases hb : bit (c.path k) d = true
    · have hm : k ∈ ks.filter fun k => bit (c.path k) d := by simp [hk, hb]
      have hn := List.ne_nil_of_mem hm
      simp only [hb, hn, ite_true, ite_false, false_and, and_false]
      exact ⟨hr h.2 hm, show_no_cut h.1⟩
    · have hm : k ∈ ks.filter fun k => !bit (c.path k) d := by simp [hk, hb]
      have hn := List.ne_nil_of_mem hm
      simp only [hb, hn, ite_false, false_and, and_false, Bool.false_eq_true]
      exact ⟨hl h.1 hm, show_no_cut h.2⟩

/-- A leaf with the path of a key that is asked for is open, since the way of that key ends there. -/
theorem show_apart {t : Tree H} {ks : List Key} {k : Key} {d : Nat} (h : t.IsWhole) (hp : Placed c t d)
    (hk : k ∈ ks ∨ ∀ e ∈ t.leaves, c.path e.1 ≠ c.path k) : Apart c (t.show_ c ks d) k := by
  induction t generalizing ks d with
  | empty => trivial
  | leaf k' v =>
    simp only [Tree.show_]
    split
    · trivial
    · rename_i hn
      rcases hk with hk | hk
      · exact fun he => hn (List.any_eq_true.2 ⟨k, hk, by simp [he]⟩)
      · exact hk (k', v) (by simp [Tree.leaves])
  | cut | closed => exact h.elim
  | node l r hl hr =>
    have side : ∀ (t x : Tree H) (a b : List Key), Apart c x k →
        Apart c (if a = [] ∧ b = [] then (match t with | .empty => .empty | t => .cut (t.hash c) t.sums) else x) k := by
      intro t x a b hx
      split
      · cases t <;> trivial
      · exact hx
    simp only [Tree.show_]
    refine ⟨side l _ _ _ (hl h.1 hp.2.2.1 ?_), side r _ _ _ (hr h.2 hp.2.2.2 ?_)⟩
    · rcases hk with hk | hk
      · by_cases hb : bit (c.path k) d = true
        · refine .inr fun e he hs => ?_
          have := hp.1 e he
          simp_all
        · exact .inl (by simp [hk, hb])
      · exact .inr fun e he => hk e (List.mem_append_left _ he)
    · rcases hk with hk | hk
      · by_cases hb : bit (c.path k) d = true
        · exact .inl (by simp [hk, hb])
        · refine .inr fun e he hs => ?_
          have := hp.2.1 e he
          simp_all
      · exact .inr fun e he => hk e (List.mem_append_right _ he)

theorem cut_read [DecidableEq H] {t : Tree H} (h : t.IsWhole) (hn : t ≠ .empty) :
    (Tree.cut (t.hash c) t.sums).isRead c ∨ Collision c (inputs c t ++ [.nothing]) := by
  by_cases he : t.hash c = c.hash .nothing
  · cases t with
    | empty => exact absurd rfl hn
    | cut | closed => exact h.elim
    | leaf | node => exact .inr ⟨_, List.mem_append_left _ (top_in c _), .nothing, by simp, by simp [top], he⟩
  · exact .inl (by simp [Tree.isRead, he])

theorem show_read [DecidableEq H] {t : Tree H} {ks : List Key} {d : Nat} (h : t.IsWhole) :
    (t.show_ c ks d).isRead c ∨ Collision c (inputs c t ++ inputs c (t.show_ c ks d)) := by
  induction t generalizing ks d with
  | empty => exact .inl rfl
  | leaf => simp only [Tree.show_]; split <;> exact .inl rfl
  | cut | closed => exact h.elim
  | node l r hl hr =>
    simp only [Tree.show_, Tree.isRead, Bool.and_eq_true]
    have side : ∀ (t x : Tree H) (a b : List Key), t.IsWhole → (x.isRead c ∨ Collision c (inputs c t ++ inputs c x)) →
        let shown := if a = [] ∧ b = [] then (match t with | .empty => .empty | t => .cut (t.hash c) t.sums) else x
        (Tree.isRead c shown ∨ Collision c (inputs c t ++ inputs c shown)) := by
      intro t x a b ht hx
      dsimp only
      split
      · cases t with
        | empty => exact .inl rfl
        | cut | closed => exact ht.elim
        | leaf | node => exact cut_read ht (by simp)
      · exact hx
    rcases side l _ _ _ h.1 (hl h.1) with a | a
    · rcases side r _ _ _ h.2 (hr h.2) with b | b
      · exact .inl ⟨a, b⟩
      · exact .inr (b.mono right_in)
    · exact .inr (a.mono left_in)

theorem complete : Complete := by
  intro H _ c steps s s' p hr hs
  have h := stays_whole hr
  have hp := stays_placed hr
  refine (show_read (ks := touched c p s) (d := 0) h).imp_left fun hr => ?_
  have ho : State.Shows c ⟨s.head, s.money, s.tree.show_ c (touched c p s) 0⟩ s := ⟨rfl, rfl, show_shows h⟩
  obtain ⟨t, ht⟩ := covers_run ho (fun k hk => ⟨show_covers h hk, show_apart h hp (.inl hk)⟩) hs
  obtain ⟨_, hx, h'⟩ := run_shows ho ht
  rw [hs] at hx
  cases hx
  simp only [check, witness, State.checkpoint, hr, ho.2.2.same, true_and, ite_true, ht]
  simp [bind, Except.bind, pure, Except.pure, h'.1, h'.2.1, h'.2.2.same]

/-! ## How large that witness is -/

theorem filter_both (f : Key → Bool) (ks : List Key) :
    (ks.filter f).length + (ks.filter fun k => !f k).length = ks.length := by
  induction ks with
  | nil => rfl
  | cons k rest ih => cases h : f k <;> simp [h] <;> omega

/-- Where no way goes, at most a node is shown with nothing under it. -/
theorem show_beside {t : Tree H} {d : Nat} (h : t.IsWhole) : (t.show_ c [] d).opened = 0 ∧ (t.show_ c [] d).pieces ≤ 3 := by
  cases t with
  | empty => simp [Tree.show_, Tree.opened, Tree.pieces]
  | leaf => simp [Tree.show_, Tree.opened, Tree.pieces]
  | cut | closed => exact h.elim
  | node l r => cases l <;> cases r <;> simp [Tree.show_, Tree.opened, Tree.pieces]

theorem show_small {t : Tree H} {ks keys : List Key} {d : Nat} (h : t.IsWhole) (hl : Low t d) (hn : ks ≠ [])
    (hs : ∀ k ∈ ks, k ∈ keys) :
    (t.show_ c ks d).opened ≤ keys.length ∧ (t.show_ c ks d).pieces ≤ 1 + 4 * ((256 - d) * keys.length) := by
  have some_ : 0 < keys.length := by
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil ks hn
    exact List.length_pos_of_mem (hs k hk)
  induction t generalizing ks keys d with
  | empty => simp [Tree.show_, Tree.opened, Tree.pieces]
  | leaf => simp only [Tree.show_]; split <;> simp [Tree.opened, Tree.pieces] <;> omega
  | cut | closed => exact h.elim
  | node l r il ir =>
    have both := filter_both (fun k => bit (c.path k) d) keys
    have mine : ∀ (f : Key → Bool), ∀ k ∈ ks.filter f, k ∈ keys.filter f := by
      intro f k hk
      simp only [List.mem_filter] at hk ⊢
      exact ⟨hs k hk.1, hk.2⟩
    have more : ∀ (f : Key → Bool), ks.filter f ≠ [] → 0 < (keys.filter f).length := by
      intro f hf
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hf
      exact List.length_pos_of_mem (mine f k hk)
    -- The next level has one less below it.
    obtain ⟨n, hd⟩ : ∃ n, 256 - d = n + 1 := ⟨255 - d, by have := hl.1; omega⟩
    have hd' : 256 - (d + 1) = n := by omega
    have shared : n * keys.length = n * (keys.filter fun k => bit (c.path k) d).length +
        n * (keys.filter fun k => !bit (c.path k) d).length := by rw [← both, Nat.mul_add]
    have hright := fun hf => ir (ks := ks.filter fun k => bit (c.path k) d) h.2 hl.2.2 hf (mine _) (more _ hf)
    have hleft := fun hf => il (ks := ks.filter fun k => !bit (c.path k) d) h.1 hl.2.1 hf (mine _) (more _ hf)
    rw [hd'] at hright hleft
    simp only [Tree.show_, hd, Nat.add_mul, Nat.one_mul]
    by_cases hr : (ks.filter fun k => bit (c.path k) d) = [] <;> by_cases hf : (ks.filter fun k => !bit (c.path k) d) = []
    · have := filter_both (fun k => bit (c.path k) d) ks
      rw [hr, hf] at this
      exact absurd (List.length_eq_zero_iff.1 this.symm) hn
    · have a := hleft hf
      have b := show_beside (c := c) (d := d + 1) h.2
      simp only [hr, hf, and_true, and_false, ite_false, Tree.opened, Tree.pieces]
      omega
    · have a := hright hr
      have b := show_beside (c := c) (d := d + 1) h.1
      simp only [hr, hf, and_true, and_false, ite_false, Tree.opened, Tree.pieces]
      omega
    · have a := hleft hf
      have b := hright hr
      simp only [hr, hf, and_false, ite_false, Tree.opened, Tree.pieces]
      omega

theorem small : Small := by
  intro H c steps s p keys hr hk
  have h := stays_whole hr
  by_cases hn : touched c p s = []
  · have := show_beside (c := c) (d := 0) h
    simp only [witness, hn]
    omega
  · have := show_small (c := c) h (stays_low hr) hn hk
    simp only [witness]
    omega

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
