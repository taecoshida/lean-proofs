module
public import Sandwich
@[expose] public section

/-! Lower density in the finite sandwich lemma. -/
open Filter Real Topology
namespace Kalai

theorem pointwise (d n : ℕ) (hd : 1 ≤ d) (hn : d+1 ≤ n) :
    L d - err d n ≤ density d n := by
  have : NeZero n := ⟨by omega⟩
  have hr : 0 < ((n-1).choose d:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d ≤ n-1)
  rw [density,le_div_iff₀ hr,mul_comm]
  apply log_density hd hn (max_positive d)
  have hh := Nat.mul_le_mul_left ((n-1).choose d).factorial (sandwich_sq hd hn).1
  rw [← mul_assoc _ _ ((maximumOrder d n)^2),← Nat.descFactorial_eq_factorial_mul_choose] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _))

theorem lower_density {d : ℕ} (hd : 1 ≤ d) :
    L d ≤ liminf (density d) atTop := by
  have h : Tendsto (fun n => L d - err d n) atTop (𝓝 (L d)) := by
    simpa using (tendsto_const_nhds (x:=L d)).sub (err_limit d)
  have hu : ∀ᶠ n : ℕ in atTop, density d n ≤ log ((d+1:ℕ):ℝ)/(2*log 2) := by
    filter_upwards [eventually_ge_atTop (d+1)] with n hn
    exact (sandwich hd hn).2.2
  refine h.liminf_eq.symm.trans_le (liminf_le_liminf ?_ ?_
    (isCoboundedUnder_ge_of_eventually_le _ hu))
  · filter_upwards [eventually_ge_atTop (d+1)] with n hn
    exact pointwise d n hd hn
  exact isBoundedUnder_of_eventually_ge
    (h.eventually (le_mem_nhds (show L d - 1 < L d by linarith)))
end Kalai
#print axioms Kalai.pointwise
#print axioms Kalai.lower_density
