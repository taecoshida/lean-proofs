module

public import HomotopyTypes.Blocks.Track
public import HomotopyTypes.Main

@[expose] public section

/-!
# The realization theorem with many blocks
-/

open Finset

namespace HomotopyTypes.Blocks

theorem slot_lt {s p : ℕ} (x : Aux) (y : Fin p) : s + 1 + (x.rank * p + y.1) < s + 12 * p + 1 := by
  have h1 := x.rank_lt
  have h2 := y.2
  have : (x.rank + 1) * p ≤ 12 * p := Nat.mul_le_mul_right p (by omega)
  rw [add_mul] at this
  omega

/-- The frame on `Fin (s + 12 p + 1)`. -/
def finFrame (s p : ℕ) : Frame (Fin (s + 12 * p + 1)) s (Aux ×ₗ Fin p) where
  main i := ⟨i.1 + 1, by omega⟩
  aux u := ⟨s + 1 + ((ofLex u).1.rank * p + (ofLex u).2.1), slot_lt _ _⟩
  main_mono i j h := by simp only [Fin.lt_def] at *; omega
  aux_mono u v h := by
    simp only [Fin.lt_def]
    rcases Prod.Lex.lt_iff.mp h with h | ⟨h1, h2⟩
    · have h : (ofLex u).1.rank < (ofLex v).1.rank := h
      have h3 := (ofLex u).2.2
      have := Nat.mul_le_mul_right p (show (ofLex u).1.rank + 1 ≤ _ from h)
      rw [add_mul] at this
      omega
    · have h2 : (ofLex u).2.1 < (ofLex v).2.1 := h2
      rw [h1]; omega
  main_lt_aux i x := by simp only [Fin.lt_def]; omega
  bot_lt_main i := by
    rw [bot_lt_iff_ne_bot]; intro h
    have : i.1 + 1 = 0 := congrArg Fin.val h
    omega
  bot_lt_aux x := by
    rw [bot_lt_iff_ne_bot]; intro h
    have : s + 1 + ((ofLex x).1.rank * p + (ofLex x).2.1) = 0 := congrArg Fin.val h
    omega

/-- The realization theorem for a given track, with at least one summand. -/
theorem realize_track_pos {s k N p r : ℕ} (L : Track s k N (Aux ×ₗ Fin p)) {l m : Fin (r + 1) → ℕ}
    (hl : ∀ i, 0 < l i) (hm : ∀ i, 1 ≤ m i) (hml : ∀ i, m i ≤ 2 ^ l i) (hcap : ∑ i, l i ≤ N) :
    ∃ T : Set (Finset (Fin (s + 12 * p + 1))), IsComplex T ∧ (∀ G, G.card ≤ k + 2 → G ∈ T) ∧
      (∀ G ∈ T, G.card ≤ k + 3) ∧ Nonempty (Homology T (k + 2) ≃+ ∀ i, ZMod (m i)) ∧
      ∀ j, j ≠ k + 2 → Subsingleton (Homology T j) := by
  classical
  have hdig := fun i => exists_digits (l i) (m i) (by exact_mod_cast hm i) (by exact_mod_cast hml i)
  choose X x1 x2 x3 using hdig
  let D : Setup (Fin (s + 12 * p + 1)) s k N (Aux ×ₗ Fin p) (Fin (r + 1)) :=
    { F := finFrame s p, L := L, ℓ := l, pos := fun i t => offset l i + t, X := X, m := m,
      m_pos := hm, ℓ_pos := hl
      pos_lt := by
        intro i t ht
        have := offset_le l i
        change offset l i + t < _
        omega
      pos_succ := fun i t => rfl
      pos_inj := by
        intro i t i' t' ht ht' h
        have h : offset l i + t = offset l i' + t' := h
        rcases lt_trichotomy i i' with e | rfl | e
        · have := offset_lt l e; omega
        · exact ⟨rfl, by omega⟩
        · have := offset_lt l e; omega
      X_zero := x1, X_last := x2, digit := x3 }
  have hE := D.isExtra
  refine ⟨D.complex, complexOf_isComplex hE, ?_, ?_, D.homology_eq, ?_⟩
  · intro G hG; exact Or.inl (by omega)
  · intro G hG; have := card_le hE hG; omega
  · intro j hj
    rcases Nat.lt_trichotomy j (k + 3) with h1 | rfl | h1
    · exact homology_low (by omega)
    · exact D.top_vanishes
    · exact homology_high hE (by omega)

/-- The realization theorem for a given track. -/
theorem realize_track {s k N p r : ℕ} (hN : 0 < N) (L : Track s k N (Aux ×ₗ Fin p)) (m : Fin r → ℕ)
    (hm : ∀ i, 2 ≤ m i) (hcap : ∑ i, Nat.clog 2 (m i) ≤ N) :
    ∃ T : Set (Finset (Fin (s + 12 * p + 1))), IsComplex T ∧ (∀ G, G.card ≤ k + 2 → G ∈ T) ∧
      (∀ G ∈ T, G.card ≤ k + 3) ∧ Nonempty (Homology T (k + 2) ≃+ ∀ i, ZMod (m i)) ∧
      ∀ j, j ≠ k + 2 → Subsingleton (Homology T j) := by
  cases r with
  | zero =>
    obtain ⟨T, h1, h2, h3, ⟨e⟩, h5⟩ := realize_track_pos L (r := 0) (l := fun _ => 1)
      (m := fun _ => 1) (by simp) (by simp) (by simp) (by simp; omega)
    refine ⟨T, h1, h2, h3, ⟨?_⟩, h5⟩
    have s1 : Subsingleton (Fin 1 → ZMod 1) := inferInstance
    have s2 : Subsingleton (Homology T (k + 2)) := e.toEquiv.subsingleton
    exact { toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun _ => Subsingleton.elim _ _,
            right_inv := fun _ => Subsingleton.elim _ _, map_add' := fun _ _ => by simp }
  | succ r =>
    exact realize_track_pos L (l := fun i => Nat.clog 2 (m i))
      (fun i => Nat.clog_pos (by norm_num) (hm i)) (fun i => by have := hm i; omega)
      (fun i => Nat.le_pow_clog (by norm_num) _) hcap

/-- A list with one empty set. -/
def emptyLayout (s : ℕ) : Layout s 0 1 where
  S _ := ∅
  col u := .short (if u = 0 then 0 else 1)
  card_eq _ _ := rfl
  inj u hu v hv _ := by omega
  col_ne u hu := by obtain rfl : u = 0 := by omega
                    simp
  join u hu := by omega

/-- The realization theorem in dimension two. -/
theorem realize_two {s p r : ℕ} (hp : p.Prime) (h13 : 13 ≤ p) (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hcap : ∑ i, Nat.clog 2 (m i) ≤ (p - 1) * (p - 1)) :
    ∃ T : Set (Finset (Fin (s + 12 * p + 1))), IsComplex T ∧ (∀ G, G.card ≤ 2 → G ∈ T) ∧
      (∀ G ∈ T, G.card ≤ 3) ∧ Nonempty (Homology T 2 ≃+ ∀ i, ZMod (m i)) ∧
      ∀ j, j ≠ 2 → Subsingleton (Homology T j) := by
  obtain ⟨L⟩ := exists_track (by norm_num) (emptyLayout s) (by simp [emptyLayout]) hp h13
  refine realize_track (k := 0) ?_ L m hm (by omega)
  have : 0 < (p - 1) * (p - 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- A list whose first and last color differ. -/
theorem exists_layout_trim {s d N : ℕ} (hd : 3 ≤ d) (hs : d ≤ s)
    (hN : N + 3 ≤ (s - 1).choose (d - 2) + (s - 2).choose (d - 3)) (_hN' : 0 < N) :
    ∃ M, N ≤ M ∧ ∃ L : Layout s (d - 2) M, L.col M ≠ L.col 0 := by
  have h := words_length_ge s (s - (d - 2)) (by omega) (by omega)
  have e1 : (s - 1).choose (s - (d - 2) - 1) = (s - 1).choose (d - 2) := by
    rw [show s - (d - 2) - 1 = s - 1 - (d - 2) by omega]
    exact Nat.choose_symm (by omega)
  have e2 : (s - 2).choose (s - (d - 2) - 1) = (s - 2).choose (d - 3) := by
    rw [show s - (d - 2) - 1 = s - 2 - (d - 3) by omega]
    exact Nat.choose_symm (by omega)
  obtain ⟨L⟩ := exists_layout (s := s) (h := s - (d - 2)) (N := N + 1) (by omega) (by omega)
    (by omega)
  rw [show s - (s - (d - 2)) = d - 2 by omega] at L
  by_cases hc : L.col (N + 1) = L.col 0
  · let L' : Layout s (d - 2) N :=
      { S := L.S
        col := L.col
        card_eq := fun u hu => L.card_eq u (by omega)
        inj := fun u hu v hv => L.inj u (by omega) v (by omega)
        col_ne := fun u hu => L.col_ne u (by omega)
        join := by
          intro u hu
          obtain ⟨V, x, y, h1, h2, h3, h4, h5⟩ := L.join u (by omega)
          exact ⟨V, x, y, h1, h2, h3, h4, fun w hw v hv => h5 w hw v (by omega)⟩ }
    refine ⟨N, le_rfl, L', ?_⟩
    change L.col N ≠ L.col 0
    rw [← hc]; exact L.col_ne N (by omega)
  · exact ⟨N + 1, by omega, L, hc⟩

/-- The realization theorem for `d ≥ 3` with `12 p` auxiliary vertices. -/
theorem realize_blocks {s d p r : ℕ} (hd : 3 ≤ d) (hs : d ≤ s) (hp : p.Prime) (h13 : 13 ≤ p)
    (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hC : 4 ≤ (s - 1).choose (d - 2) + (s - 2).choose (d - 3))
    (hcap : ∑ i, Nat.clog 2 (m i) ≤
      ((s - 1).choose (d - 2) + (s - 2).choose (d - 3) - 3) * ((p - 1) * (p - 1))) :
    ∃ T : Set (Finset (Fin (s + 12 * p + 1))), IsComplex T ∧ (∀ G, G.card ≤ d → G ∈ T) ∧
      (∀ G ∈ T, G.card ≤ d + 1) ∧ Nonempty (Homology T d ≃+ ∀ i, ZMod (m i)) ∧
      ∀ j, j ≠ d → Subsingleton (Homology T j) := by
  obtain ⟨M, hM, L, hL⟩ := exists_layout_trim (N := (s - 1).choose (d - 2) + (s - 2).choose (d - 3) - 3)
    hd hs (by omega) (by omega)
  obtain ⟨L'⟩ := exists_track (by omega) L hL hp h13
  have hq : 0 < (p - 1) * (p - 1) := Nat.mul_pos (by omega) (by omega)
  have := realize_track (Nat.mul_pos (by omega) hq) L' m hm
    (hcap.trans (Nat.mul_le_mul_right _ hM))
  rwa [show d - 2 + 2 = d by omega, show d - 2 + 3 = d + 1 by omega] at this

end HomotopyTypes.Blocks
