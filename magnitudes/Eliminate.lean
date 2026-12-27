import Duo

/-! Local elimination common to both extensions, adapted from
HexMin.Family. Only lines with a new fixed symbol are used. -/
namespace HexMin
set_option maxRecDepth 40000
set_option maxHeartbeats 2200000
variable {n : Nat} {a b c a' b' c' : Nat}

abbrev addPart (T : List (List Nat × Int)) (n a b c a' b' c' : Nat) : Fn :=
  fun x y z => look T [code a a' n x, code b b' n y, code c c' n z]

theorem clearNew (ca : CodeOk a a' n) (cb : CodeOk b b' n) (cc : CodeOk c c' n)
    (h : Fn)
    (hs : ∀ x y z, ¬ (x < n ∧ y < n ∧ z < n) → h x y z ≠ 0 →
      addPart T1 n a b c a' b' c' x y z ≠ 0 ∨ addPart T2 n a b c a' b' c' x y z ≠ 0)
    (hX : ∀ y z, ¬ spX y z → sumN (n+2) (fun x => h x y z) = 0)
    (hY : ∀ x z, ¬ spY x z → sumN (n+2) (fun y => h x y z) = 0)
    (hZ : ∀ x y, ¬ spZ x y → sumN (n+2) (fun z => h x y z) = 0)
    (h1 : h a b n = 0) (h2 : h a' b' (n+1) = 0) :
    ∀ x y z, ¬ (x < n ∧ y < n ∧ z < n) → h x y z = 0 := by
  have bdT : ∀ T, bdOk 6 T = true → ∀ x y z, look T [code a a' n x, code b b' n y, code c c' n z] ≠ 0 →
      code a a' n x < 6 ∧ code b b' n y < 6 ∧ code c c' n z < 6 := fun T hT x y z h => bdOk_bd hT h
  -- a nonzero value at a point with a new coordinate comes from the tables
  have hnew : ∀ x y z, ¬ (x < n ∧ y < n ∧ z < n) → h x y z ≠ 0 →
      code a a' n x < 6 ∧ code b b' n y < 6 ∧ code c c' n z < 6 ∧
      [code a a' n x, code b b' n y, code c c' n z] ∈ newPts := by
    intro x y z hn hne
    have hany : ([code a a' n x, code b b' n y, code c c' n z].any (4 ≤ ·)) = true := by
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
      by_cases hx : x < n
      · by_cases hy : y < n
        · exact .inr (.inr (code_new cc (by omega)))
        · exact .inr (.inl (code_new cb (by omega)))
      · exact .inl (code_new ca (by omega))
    rcases hs x y z hn hne with hh | hh
    · unfold addPart at hh
      have := bdT T1 T_bd.1 x y z hh
      exact ⟨this.1, this.2.1, this.2.2, List.mem_filter.2 ⟨List.mem_append_left _ (look_mem hh), hany⟩⟩
    · unfold addPart at hh
      have := bdT T2 T_bd.2 x y z hh
      exact ⟨this.1, this.2.1, this.2.2, List.mem_filter.2 ⟨List.mem_append_right _ (look_mem hh), hany⟩⟩
  -- the symbolic copy of h on new points
  let hs' : Fn := fun s t u => if s < 6 ∧ t < 6 ∧ u < 6 ∧ (4 ≤ s ∨ 4 ≤ t ∨ 4 ≤ u) then h (val a a' n s) (val b b' n t) (val c c' n u) else 0
  have notold : ∀ s t u, (4 ≤ s ∨ 4 ≤ t ∨ 4 ≤ u) → ¬ (val a a' n s < n ∧ val b b' n t < n ∧ val c c' n u < n) := by
    intro s t u h4 hh
    rcases h4 with h4 | h4 | h4
    · have := val_new (a := a) (a' := a') (n := n) h4; omega
    · have := val_new (a := b) (a' := b') (n := n) h4; omega
    · have := val_new (a := c) (a' := c') (n := n) h4; omega
  obtain ⟨R, hR, hcov⟩ := T_force
  have key := force_sound (q := 6) (S := newPts) (ap hs')
    (by intro p hp
        match p, hp with
        | [s,t,u], hp =>
          simp only [ap, hs'] at hp
          split at hp
          case isFalse => exact absurd rfl hp
          case isTrue hc =>
            have := (hnew _ _ _ (notold s t u hc.2.2.2) hp).2.2.2
            rwa [code_val ca hc.1, code_val cb hc.2.1, code_val cc hc.2.2.1] at this)
    (by intro i p hok _
        match i, p, hok with
        | 0, [s,t,u], hok =>
          simp only [okS, decide_eq_true_eq] at hok
          have hno : ∀ x, ¬ (x < n ∧ val b b' n t < n ∧ val c c' n u < n) := by
            intro x hh; rcases hok.2.2 with h4 | h4
            · have := val_new (a := b) (a' := b') (n := n) h4; omega
            · have := val_new (a := c) (a' := c') (n := n) h4; omega
          have := hX (val b b' n t) (val c c' n u) (by have := hno 0; have := ca.h1; unfold spX; omega)
          rw [sum_sym ca _ (fun x _ hne => by have := (hnew _ _ _ (hno x) hne).1; omega)] at this
          rw [← this]; apply sumN_congr; intro v hv
          simp only [List.set_cons_zero, ap, hs']; rw [ite_eq_left ⟨hv, hok.1, hok.2.1, by omega⟩]
        | 1, [s,t,u], hok =>
          simp only [okS, decide_eq_true_eq] at hok
          have hno : ∀ x, ¬ (val a a' n s < n ∧ x < n ∧ val c c' n u < n) := by
            intro x hh; rcases hok.2.2 with h4 | h4
            · have := val_new (a := a) (a' := a') (n := n) h4; omega
            · have := val_new (a := c) (a' := c') (n := n) h4; omega
          have := hY (val a a' n s) (val c c' n u) (by have := hno 0; have := ca.h1; unfold spY; omega)
          rw [sum_sym cb _ (fun x _ hne => by have := (hnew _ _ _ (hno x) hne).2.1; omega)] at this
          rw [← this]; apply sumN_congr; intro v hv
          simp only [List.set_cons_zero, List.set_cons_succ, ap, hs']; rw [ite_eq_left ⟨hok.1, hv, hok.2.1, by omega⟩]
        | 2, [s,t,u], hok =>
          simp only [okS, decide_eq_true_eq] at hok
          have hno : ∀ x, ¬ (val a a' n s < n ∧ val b b' n t < n ∧ x < n) := by
            intro x hh; rcases hok.2.2 with h4 | h4
            · have := val_new (a := a) (a' := a') (n := n) h4; omega
            · have := val_new (a := b) (a' := b') (n := n) h4; omega
          have := hZ (val a a' n s) (val b b' n t) (by have := hno 0; have := ca.h1; unfold spZ; omega)
          rw [sum_sym cc _ (fun x _ hne => by have := (hnew _ _ _ (hno x) hne).2.2.1; omega)] at this
          rw [← this]; apply sumN_congr; intro v hv
          simp only [List.set_cons_zero, List.set_cons_succ, ap, hs']; rw [ite_eq_left ⟨hok.1, hok.2.1, hv, by omega⟩])
    SO _ R (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
               rcases hp with rfl | rfl
               · show hs' 2 2 4 = 0; simp only [hs']; rw [ite_eq_left (by decide)]; exact h1
               · show hs' 3 3 5 = 0; simp only [hs']; rw [ite_eq_left (by decide)]; exact h2) hR
  have hnz : ∀ x y z, ¬ (x < n ∧ y < n ∧ z < n) → h x y z = 0 := by
    intro x y z hn
    apply Classical.byContradiction; intro hne
    obtain ⟨c1, c2, c3, hm⟩ := hnew x y z hn hne
    have h0 := key _ (List.contains_iff_mem.1 ((List.all_eq_true.1 hcov) _ hm))
    simp only [ap, hs'] at h0
    rw [ite_eq_left ⟨c1, c2, c3, by
      by_cases hx : x < n
      · by_cases hy : y < n
        · exact .inr (.inr (code_new cc (by omega)))
        · exact .inr (.inl (code_new cb (by omega)))
      · exact .inl (code_new ca (by omega))⟩,
      val_code (by omega), val_code (by omega), val_code (by omega)] at h0
    exact hne h0
  exact hnz
end HexMin
