import AllPrimes

/-! Strengthen PteEleven.Witness.exists_partner by retaining the
injectivity established by its disjoint-ball argument. -/
namespace PteEleven
open Polynomial

def splitsAt (p : ℕ) [Fact p.Prime] (A : Multiset ℤ) (c : ℤ) :=
  ∃ B : Multiset ℤ_[p], B.card = 11 ∧ B.Nodup ∧
    rootPoly (A.map (Int.cast : ℤ → ℤ_[p])) - rootPoly B = C (c : ℤ_[p])

variable {p : ℕ} [hp : Fact p.Prime]

theorem distinct_partner {L : List ℤ} {c : ℤ} {n : ℕ} {r : Fin n → ℤ} {d : Fin n → ℕ}
    (hL : L.length = n) (hn : 1 ≤ n) (h : Certificate p L c n r d) :
    ∃ B : Multiset ℤ_[p], B.card = n ∧ B.Nodup ∧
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
  refine ⟨B, hB, Finset.univ.nodup.map hinj, ?_⟩
  have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [← hroots, hB, hdeg])
  rw [← hroots] at this
  rw [rootPoly, rootPoly] at *
  rw [show (B.map fun a => X - C a).prod = G from this]
  simp only [G, rootPoly]
  ring

end PteEleven
#print axioms PteEleven.distinct_partner
