module
public import PivotFactors
@[expose] public section

/-! Two integrated lower estimates, by padding with ones and by
comparison to equal row weights. -/
open Finset intervalIntegral
namespace Pivot
noncomputable section
variable {I : Type} {s : ℕ}

theorem pad (S : Finset I) (y : I → ℝ) (hs : 0 < s) (hc : S.card ≤ s)
    (hy : ∀ i ∈ S, 0 ≤ y i) :
    (s:ℝ) * (∏ i ∈ S, y i) ≤ (s:ℝ) - S.card + ∑ i ∈ S, (y i)^s := by
  let T := S.disjSum (range (s-S.card))
  let z : I ⊕ ℕ → ℝ := Sum.elim (fun i => y i ^ s) (fun _ => 1)
  have ht : T.card = s := by simp [T,Nat.add_sub_of_le hc]
  have hz : ∀ i ∈ T, 0 ≤ z i := by
    rintro (i|j) hi
    · exact pow_nonneg (hy i (by simpa [T] using hi)) _
    · exact zero_le_one
  have h := Real.geom_mean_le_arith_mean T (fun _ => 1) z
    (by simp) (by simpa [ht] using hs) hz
  simp only [Real.rpow_one,one_mul,sum_const,nsmul_eq_mul,mul_one,ht] at h
  have hp : ∏ i ∈ T, z i = (∏ i ∈ S, y i)^s := by simp [T,z,prod_pow]
  have hq : ∑ i ∈ T, z i = (∑ i ∈ S, y i^s) + ((s:ℝ) - S.card) := by
    simp [T,z,Nat.cast_sub hc]
  rw [hp,hq,Real.pow_rpow_inv_natCast (prod_nonneg hy) hs.ne',
    le_div_iff₀ (by positivity),mul_comm,add_comm] at h
  exact h

theorem mass_average (w : I → ℕ) (S : Finset I) (hs : 0 < s) (hc : S.card ≤ s) :
    (∑ i ∈ S, f (w i) s / s) ≤ mass w S := by
  let z := fun i (x:ℝ) => (1 - x^w i)^s
  have hi : ∀ i ∈ S, IntervalIntegrable (z i) MeasureTheory.volume 0 1 :=
    fun i _ => Continuous.intervalIntegrable (by unfold z; fun_prop) _ _
  have hsum : IntervalIntegrable (fun x => ∑ i ∈ S, z i x) MeasureTheory.volume 0 1 := by
    convert IntervalIntegrable.sum S hi using 1
    ext; rw [Finset.sum_apply]
  have h := integral_mono_on (μ:=MeasureTheory.volume) (a:=0) (b:=1) zero_le_one
    (f:=fun x => (s:ℝ) * F w S x)
    (g:=fun x => ((s:ℝ)-S.card) + ∑ i ∈ S, z i x)
    ((continuous_const.mul (continuous_F w S)).intervalIntegrable _ _)
    (intervalIntegrable_const.add hsum)
    (fun x hx => pad S (fun i => 1 - x^w i) hs hc
      (fun _ _ => sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)))
  rw [integral_const_mul,integral_add intervalIntegrable_const hsum,
    integral_const,integral_finsetSum hi] at h
  simp only [sub_zero,one_smul] at h
  simp_rw [f_integral]
  rw [← sum_div,div_le_iff₀ (by positivity),sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,mass]
  unfold z at h
  linarith only [h]

theorem mass_lower (w : I → ℕ) (S : Finset I) (a : ℕ) (hw : ∀ i ∈ S, w i ≤ a) :
    f a S.card ≤ mass w S := by
  rw [← const_mass a S,mass,mass]
  refine sub_le_sub_left (integral_mono_on zero_le_one
    ((continuous_F _ _).intervalIntegrable _ _) ((continuous_F _ _).intervalIntegrable _ _) ?_) _
  intro x hx
  apply prod_le_prod₀ (fun i _ => sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))
  exact fun i hi => sub_le_sub_left (pow_le_pow_of_le_one hx.1 hx.2 (hw i hi)) _
end
end Pivot
#print axioms Pivot.mass_average
#print axioms Pivot.mass_lower
