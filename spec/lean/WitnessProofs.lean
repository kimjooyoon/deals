import Placement

namespace Deals
open Claims
variable {H : Type} {c : Hashing H}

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

end Deals
