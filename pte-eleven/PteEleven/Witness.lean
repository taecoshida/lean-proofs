module

public import PteEleven.Basic

@[expose] public section

/-!
# Examples by Hensel lifting

`exists_partner` turns a finite integer certificate into a second multiset of `p`-adic roots. The
certificate lists approximate roots `r` with a number `d` such that `F(r) - C` is divisible by
`p ^ (2 d + 1)` and `F'(r)` is divisible by `p ^ d` but not by `p ^ (d + 1)`.
-/

open Polynomial

namespace PteEleven

/-- The value at `r` of the monic polynomial with roots `L`. -/
def value (r : ℤ) : List ℤ → ℤ
  | [] => 1
  | a :: L => (r - a) * value r L

/-- The derivative at `r` of the monic polynomial with roots `L`. -/
def slope (r : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: L => value r L + (r - a) * slope r L

theorem eval_rootPoly (r : ℤ) (L : List ℤ) : (rootPoly (L : Multiset ℤ)).eval r = value r L := by
  induction L with
  | nil => simp [value, rootPoly]
  | cons a L ih => rw [← Multiset.cons_coe, rootPoly_cons, eval_mul, ih]; simp [value]

theorem eval_derivative_rootPoly (r : ℤ) (L : List ℤ) :
    (derivative (rootPoly (L : Multiset ℤ))).eval r = slope r L := by
  induction L with
  | nil => simp [slope, rootPoly]
  | cons a L ih =>
    rw [← Multiset.cons_coe, rootPoly_cons, derivative_mul, eval_add, eval_mul, eval_mul, ih,
      eval_rootPoly]
    simp [slope]

/-- The finite certificate checked by the kernel. -/
def Certificate (p : ℕ) (L : List ℤ) (c : ℤ) (n : ℕ) (r : Fin n → ℤ) (d : Fin n → ℕ) : Prop :=
  (∀ i, (p : ℤ) ^ (2 * d i + 1) ∣ value (r i) L - c ∧ (p : ℤ) ^ d i ∣ slope (r i) L ∧
    ¬ (p : ℤ) ^ (d i + 1) ∣ slope (r i) L) ∧
  ∀ i j, i ≠ j → ¬ (p : ℤ) ^ (min (d i) (d j) + 1) ∣ r i - r j

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_lt_of_not_dvd {k : ℤ} {n : ℕ} (h : ¬ (p : ℤ) ^ (n + 1) ∣ k) :
    (p : ℝ) ^ (-(n : ℤ)) ≤ ‖(k : ℤ_[p])‖ := by
  by_contra hlt
  push Not at hlt
  apply h
  rw [← PadicInt.norm_int_le_pow_iff_dvd (p := p),
    PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
  convert hlt using 2
  push_cast
  ring

theorem exists_partner {L : List ℤ} {c : ℤ} {n : ℕ} {r : Fin n → ℤ} {d : Fin n → ℕ}
    (hL : L.length = n) (hn : 1 ≤ n) (h : Certificate p L c n r d) :
    ∃ B : Multiset ℤ_[p], B.card = n ∧
      rootPoly ((L : Multiset ℤ).map (Int.cast : ℤ → ℤ_[p])) - rootPoly B = C (c : ℤ_[p]) := by
  obtain ⟨h1, h2⟩ := h
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (0 : ℝ) < p := by linarith
  let F : ℤ[X] := rootPoly (L : Multiset ℤ) - C c
  have hv : ∀ i, (aeval ((r i : ℤ) : ℤ_[p])) F = ((value (r i) L - c : ℤ) : ℤ_[p]) := by
    intro i
    rw [← eval_rootPoly]
    simp [F, aeval_def, eval₂_at_intCast]
  have hs : ∀ i, (aeval ((r i : ℤ) : ℤ_[p])) (derivative F) = ((slope (r i) L : ℤ) : ℤ_[p]) := by
    intro i
    rw [← eval_derivative_rootPoly]
    simp [F, aeval_def, eval₂_at_intCast]
  have hn1 : ∀ i, ‖((slope (r i) L : ℤ) : ℤ_[p])‖ = (p : ℝ) ^ (-(d i : ℤ)) := by
    intro i
    apply le_antisymm
    · rw [PadicInt.norm_int_le_pow_iff_dvd]
      exact_mod_cast (h1 i).2.1
    · exact norm_lt_of_not_dvd (h1 i).2.2
  have hens : ∀ i, ∃ z : ℤ_[p], (aeval z) F = 0 ∧
      ‖z - ((r i : ℤ) : ℤ_[p])‖ < (p : ℝ) ^ (-(d i : ℤ)) := by
    intro i
    obtain ⟨z, z1, z2, -⟩ := hensels_lemma (F := F) (a := ((r i : ℤ) : ℤ_[p])) (by
      rw [hv, hs, hn1]
      have hle : ‖((value (r i) L - c : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((2 * d i + 1 : ℕ) : ℤ)) := by
        rw [PadicInt.norm_int_le_pow_iff_dvd]
        exact_mod_cast (h1 i).1
      refine hle.trans_lt ?_
      rw [← zpow_natCast, ← zpow_mul]
      apply zpow_lt_zpow_right₀ p1
      push_cast
      omega)
    exact ⟨z, z1, by rwa [hs, hn1] at z2⟩
  choose z z1 z2 using hens
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have b1 := z2 i
    have b2 := z2 j
    rw [← hij] at b2
    have c1 : (p : ℝ) ^ (-(d i : ℤ)) ≤ (p : ℝ) ^ (-((min (d i) (d j) : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ p1.le (by push_cast; omega)
    have c2 : (p : ℝ) ^ (-(d j : ℤ)) ≤ (p : ℝ) ^ (-((min (d i) (d j) : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ p1.le (by push_cast; omega)
    have hlt : ‖((r i - r j : ℤ) : ℤ_[p])‖ < (p : ℝ) ^ (-((min (d i) (d j) : ℕ) : ℤ)) := by
      have : ((r i - r j : ℤ) : ℤ_[p]) =
          (z i - ((r j : ℤ) : ℤ_[p])) + (((r i : ℤ) : ℤ_[p]) - z i) := by push_cast; ring
      rw [this]
      refine (PadicInt.nonarchimedean _ _).trans_lt (max_lt (b2.trans_le c2) ?_)
      rw [← norm_neg, neg_sub]
      exact b1.trans_le c1
    exact absurd (norm_lt_of_not_dvd (h2 i j hne)) (not_le.mpr hlt)
  let G : ℤ_[p][X] :=
    rootPoly ((L : Multiset ℤ).map (Int.cast : ℤ → ℤ_[p])) - C (c : ℤ_[p])
  have hG : G = F.map (Int.castRingHom ℤ_[p]) := by
    simp only [G, F, Polynomial.map_sub, rootPoly_map, map_C]
    rfl
  have hcard : ((L : Multiset ℤ).map (Int.cast : ℤ → ℤ_[p])).card = n := by simp [hL]
  have hdegA : (rootPoly ((L : Multiset ℤ).map (Int.cast : ℤ → ℤ_[p]))).natDegree = n := by
    rw [rootPoly_natDegree, hcard]
  have hdeg : G.natDegree = n := by
    simp only [G]
    rw [natDegree_sub_C, hdegA]
  have hmon : G.Monic := by
    have := (rootPoly_monic ((L : Multiset ℤ).map (Int.cast : ℤ → ℤ_[p]))).coeff_natDegree
    rw [hdegA] at this
    rw [Monic, leadingCoeff, hdeg]
    simp only [G, coeff_sub, coeff_C, ite_eq_right (show n ≠ 0 by omega), sub_zero, this]
  let B : Multiset ℤ_[p] := Finset.univ.val.map z
  have hB : B.card = n := by simp [B]
  have hBr : B ≤ G.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map hinj)]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    rw [mem_roots hmon.ne_zero, IsRoot, hG, eval_map]
    exact z1 i
  have hroots : B = G.roots := Multiset.eq_of_le_of_card_le hBr (by
    rw [hB, ← hdeg]; exact card_roots' _)
  refine ⟨B, hB, ?_⟩
  have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [← hroots, hB, hdeg])
  rw [← hroots] at this
  rw [rootPoly, rootPoly] at *
  rw [show (B.map fun a => X - C a).prod = G from this]
  simp only [G, rootPoly]
  ring

instance (p : ℕ) (L : List ℤ) (c : ℤ) (n : ℕ) (r : Fin n → ℤ) (d : Fin n → ℕ) :
    Decidable (Certificate p L c n r d) := inferInstanceAs (Decidable (_ ∧ _))

theorem certificate_two : Certificate 2 [0, 1, 2, 11, 12, 14, 16, 18, 19, 37, 39] (2 ^ 11) 11
    ![1, 7, 27, 35, 37, 60, 254, 330, 456, 474, 792] ![5, 6, 7, 7, 5, 7, 7, 9, 9, 9, 9] := by
  decide +kernel

theorem certificate_three : Certificate 3 [0, 7, 13, 21, 34, 35, 37, 48, 54, 77, 107] (3 ^ 6) 11
    ![23, 25, 57, 62, 64, 67, 80, 90, 97, 99, 120] ![2, 4, 4, 3, 3, 3, 3, 4, 4, 4, 4] := by
  decide +kernel

theorem certificate_five :
    Certificate 5 [43, 53, 55, 59, 76, 91, 147, 150, 164, 176, 192] (5 ^ 3) 11
    ![0, 3, 5, 9, 14, 17, 18, 22, 96, 236, 386] ![1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3] := by
  decide +kernel

theorem certificate_seven :
    Certificate 7 [28, 38, 54, 57, 76, 113, 116, 129, 139, 175, 177] (7 ^ 2) 11
    ![0, 1, 2, 4, 5, 6, 7, 13, 22, 24, 45] ![1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] := by
  decide +kernel

end PteEleven
