import Coverage

namespace Deals
open Claims
variable {H : Type} {c : Hashing H}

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

end Deals
