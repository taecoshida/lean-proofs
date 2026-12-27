import AllPlaces
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! The real roots lie strictly in the eleven disjoint intervals of
radius one, so none of them can be an integer. -/
namespace PteEleven
open Polynomial Finset
noncomputable section

def realPoly (a : Tuple11) (c : ℤ) : ℝ[X] :=
  rootPoly ((List.ofFn a : Multiset ℤ).map (Int.cast : ℤ → ℝ)) - C (c:ℝ)

def side (a : Tuple11) (i : Fin 11) (x : ℝ) :=
  ∏ j ∈ univ.erase i, (x-(a j:ℝ))

theorem factor_at (a : Tuple11) (c : ℤ) (i : Fin 11) (x : ℝ) :
    (realPoly a c).eval x = (x-a i)*side a i x - c := by
  unfold realPoly rootPoly side
  rw [← Fin.univ_val_map,Multiset.map_map,Multiset.map_map,← prod_eq_multiset_prod,eval_sub,
    eval_prod,eval_C,← mul_prod_erase _ _ (mem_univ i)]
  simp

variable {a : Tuple11} {c : ℤ}

theorem gap (ha : spaced a c) {i j : Fin 11} (h : i ≠ j) :
    (a i:ℝ) + |(c:ℝ)| + 3 < a j ∨ (a j:ℝ) + |(c:ℝ)| + 3 < a i := by
  rcases lt_or_gt_of_ne h with h|h
  · exact Or.inl (by exact_mod_cast ha i j h)
  · exact Or.inr (by exact_mod_cast ha j i h)

theorem large_side (ha : spaced a c) (i : Fin 11) (x : ℝ)
    (hx : (a i:ℝ)-1 ≤ x) (hx' : x ≤ (a i:ℝ)+1) :
    |(c:ℝ)| < |side a i x| := by
  have hb : ∀ j ∈ univ.erase i, |(c:ℝ)| + 1 < |x - (a j:ℝ)| := by
    intro j hj
    rcases gap ha (mem_erase.mp hj).1 with h|h
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  let j : Fin 11 := if i = 0 then 1 else 0
  have hj : j ∈ univ.erase i := by
    simp only [mem_erase,mem_univ,and_true,j]
    split <;> omega
  have hon : ∀ S : Finset (Fin 11), S ⊆ univ.erase i → 1 ≤ ∏ t ∈ S, |x-(a t:ℝ)| := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert t S h ih =>
      intro hs
      rw [prod_insert h]
      obtain ⟨ht,hs⟩ := insert_subset_iff.mp hs
      exact one_le_mul_of_one_le_of_one_le (by linarith [hb _ ht,abs_nonneg (c:ℝ)]) (ih hs)
  unfold side
  rw [abs_prod,← mul_prod_erase _ _ hj]
  exact lt_of_lt_of_le (by linarith [hb _ hj])
    (le_mul_of_one_le_right (abs_nonneg _) (hon _ (erase_subset _ _)))

theorem straddle (ha : spaced a c) (i : Fin 11) :
    (realPoly a c).eval ((a i:ℝ)-1) * (realPoly a c).eval ((a i:ℝ)+1) < 0 := by
  let x := (a i:ℝ)-1
  let y := (a i:ℝ)+1
  have hp : 0 < side a i x * side a i y := by
    unfold side
    rw [← prod_mul_distrib]
    apply prod_pos
    intro j hj
    rcases gap ha (mem_erase.mp hj).1 with h|h
    · exact mul_pos (by unfold x; linarith [abs_nonneg (c:ℝ)]) (by unfold y; linarith [abs_nonneg (c:ℝ)])
    · exact mul_pos_of_neg_of_neg (by unfold x; linarith [abs_nonneg (c:ℝ)])
        (by unfold y; linarith [abs_nonneg (c:ℝ)])
  have hl := large_side ha i x le_rfl (by unfold x; linarith)
  have hr := large_side ha i y (by unfold y; linarith) le_rfl
  change (realPoly a c).eval x * (realPoly a c).eval y < 0
  rw [factor_at a c i,factor_at a c i,show x-a i = -1 by unfold x; ring,
    show y-a i = 1 by unfold y; ring,neg_one_mul,one_mul]
  rcases mul_pos_iff.mp hp with h|h
  · rw [abs_of_pos h.1] at hl
    rw [abs_of_pos h.2] at hr
    exact mul_neg_of_neg_of_pos (by linarith [neg_le_abs (c:ℝ)]) (by linarith [le_abs_self (c:ℝ)])
  · rw [abs_of_neg h.1] at hl
    rw [abs_of_neg h.2] at hr
    exact mul_neg_of_pos_of_neg (by linarith [le_abs_self (c:ℝ)]) (by linarith [neg_le_abs (c:ℝ)])

theorem locate (ha : spaced a c) (i : Fin 11) :
    ∃ z : ℝ, (realPoly a c).eval z = 0 ∧ (a i:ℝ)-1 < z ∧ z < (a i:ℝ)+1 := by
  have he := straddle ha i
  have h : (a i:ℝ)-1 ≤ (a i:ℝ)+1 := by linarith
  have h0 : 0 ∈ (fun x => (realPoly a c).eval x) '' Set.Icc ((a i:ℝ)-1) ((a i:ℝ)+1) := by
    rcases mul_neg_iff.mp he with h'|h'
    · exact intermediate_value_Icc' h (realPoly a c).continuous.continuousOn ⟨h'.2.le,h'.1.le⟩
    · exact intermediate_value_Icc h (realPoly a c).continuous.continuousOn ⟨h'.1.le,h'.2.le⟩
  obtain ⟨z,⟨hl,hu⟩,hz⟩ := h0
  change (realPoly a c).eval z = 0 at hz
  refine ⟨z,hz,hl.lt_of_ne ?_,hu.lt_of_ne ?_⟩
  · intro e; rw [e,hz,zero_mul] at he; exact (lt_irrefl _) he
  · intro e; rw [← e,hz,mul_zero] at he; exact (lt_irrefl _) he

end
end PteEleven
#print axioms PteEleven.locate
