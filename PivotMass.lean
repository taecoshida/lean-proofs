module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic
@[expose] public section


/-! A deterministic deletion recurrence for the pivot probabilities.
The weight w of a row counts its *other* incident columns. -/
open Finset intervalIntegral
namespace Pivot
noncomputable section
variable {I : Type} (w : I → ℕ) (S : Finset I)

def F (x : ℝ) := ∏ i ∈ S, (1 - x ^ w i)
def mass := 1 - ∫ x in (0:ℝ)..1, F w S x
theorem continuous_F : Continuous (F w S) := by unfold F; fun_prop
@[simp] theorem empty_mass : mass w ∅ = 0 := by simp [mass,F,integral_const]

variable [DecidableEq I]

theorem mass_deriv (x : ℝ) :
    HasDerivAt (fun z => z * F w S z)
      (F w S x - ∑ i ∈ S, (w i:ℝ) * (F w (S.erase i) x - F w S x)) x := by
  have hd : ∀ i ∈ S, HasDerivAt (fun z : ℝ => 1-z^w i)
      (-(w i:ℝ) * x ^ (w i - 1)) x := by
    intro i _
    simpa using ((hasDerivAt_pow (w i) x).const_sub 1)
  have h := (hasDerivAt_id' x).mul (HasDerivAt.fun_finsetProd (u:=S)
    (f:=fun i (x:ℝ) => 1-x^w i) (f':=fun i => -(w i:ℝ) * x^(w i-1)) hd)
  convert h using 1
  · rfl
  rw [one_mul,mul_sum,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have he : F w S x = F w (S.erase i) x * (1-x^w i) := (prod_erase_mul S _ hi).symm
  rw [he,smul_eq_mul]
  change _ = x * (F w (S.erase i) x * _)
  by_cases h0 : w i = 0
  · simp [h0]
  have hx : x^w i = x^(w i-1) * x := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hx]; ring

theorem mass_rec (hne : S.Nonempty) :
    mass w S + ∑ i ∈ S, (w i:ℝ) * (mass w S - mass w (S.erase i)) = 1 := by
  have hf := (continuous_F w S).intervalIntegrable (μ:=MeasureTheory.volume) 0 1
  have hi : ∀ i ∈ S, IntervalIntegrable
      (fun x => (w i:ℝ)*(F w (S.erase i) x - F w S x)) MeasureTheory.volume 0 1 :=
    fun i _ => (continuous_const.mul ((continuous_F w (S.erase i)).sub
      (continuous_F w S))).intervalIntegrable _ _
  have hsum : IntervalIntegrable (fun x => ∑ i ∈ S, (w i:ℝ)*(F w (S.erase i) x - F w S x)) MeasureTheory.volume 0 1 := by
    convert IntervalIntegrable.sum S hi using 1
    ext x; rw [Finset.sum_apply]
  have hh := integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (f':=fun x => F w S x - ∑ i ∈ S, (w i:ℝ)*(F w (S.erase i) x - F w S x))
    (fun x _ => mass_deriv w S x) (hf.sub hsum)
  rw [integral_sub hf hsum,integral_finsetSum hi] at hh
  have h1 : F w S 1 = 0 := by simp [F,hne.ne_empty]
  simp only [integral_const_mul,h1,mul_zero,zero_mul,sub_zero] at hh
  have he : ∀ i, (∫ x in (0:ℝ)..1, F w (S.erase i) x - F w S x) =
      mass w S - mass w (S.erase i) := by
    intro i
    rw [integral_sub ((continuous_F _ _).intervalIntegrable _ _) hf,mass,mass]; ring
  simp_rw [he] at hh
  unfold mass at *
  linarith
end
end Pivot
#print axioms Pivot.mass_rec
