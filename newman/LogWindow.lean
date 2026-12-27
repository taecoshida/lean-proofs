import Normalize
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rational tangent bounds for the crossover. -/
open Real VertexCost
namespace Newman
noncomputable section
def scale := exp 1 * log 2
def target := scale⁻¹

theorem scale_window : 1.88416938 < scale ∧ scale < 1.88416939 := by
  unfold scale
  constructor
  · have h := mul_lt_mul_of_pos_right exp_one_gt_d9 (log_pos (by norm_num : (1:ℝ)<2))
    linarith only [h,log_two_gt_d9]
  · have h := mul_lt_mul_of_pos_right exp_one_lt_d9 (log_pos (by norm_num : (1:ℝ)<2))
    linarith only [h,log_two_lt_d9]

theorem scale_pos : 0 < scale := by linarith [scale_window.1]
theorem target_window : 0.5307 < target ∧ target < 0.5308 := by
  rw [target,← one_div,lt_div_iff₀ scale_pos,div_lt_iff₀ scale_pos]
  constructor <;> linarith [scale_window.1,scale_window.2]

theorem tangent (a : ℝ) (ha : 0 < a) (m n : ℕ) :
    1 - (a^m * 2^n)⁻¹ ≤ (m:ℝ)*log a + n*log 2 ∧
    (m:ℝ)*log a + n*log 2 ≤ a^m * 2^n - 1 := by
  rw [← log_pow,← log_pow,← log_mul (by positivity) (by positivity)]
  exact ⟨one_sub_inv_le_log_of_pos (by positivity),log_le_sub_one_of_pos (by positivity)⟩

theorem quotient_tangent (a : ℝ) (ha : 0 < a) :
    1 - (a^13 / 2^16)⁻¹ ≤ 13*log a - 16*log 2 ∧
    13*log a - 16*log 2 ≤ a^13 / 2^16 - 1 := by
  have he : 13*log a - 16*log 2 = log (a^13 / 2^16) := by
    rw [log_div (by positivity) (by positivity),log_pow,log_pow]
    norm_num
  rw [he]
  exact ⟨one_sub_inv_le_log_of_pos (by positivity),log_le_sub_one_of_pos (by positivity)⟩

theorem window : 0.6334870 < log scale ∧ log scale < 0.6334872 := by
  rw [scale,log_mul (exp_pos 1).ne' (log_pos (by norm_num : (1:ℝ)<2)).ne',log_exp]
  constructor
  · have hh := log_lt_log (by norm_num : (0:ℝ) < 0.69314718)
      (show 0.69314718 < log 2 by linarith only [log_two_gt_d9])
    have h := (tangent 0.69314718 (by norm_num) 87 46).1
    norm_num at h
    linarith only [h,hh,log_two_lt_d9]
  · have hh := log_lt_log (log_pos (by norm_num : (1:ℝ)<2))
      (show log 2 < 0.69314719 by linarith only [log_two_lt_d9])
    have h := (tangent 0.69314719 (by norm_num) 87 46).2
    norm_num at h
    linarith only [h,hh,log_two_gt_d9]

theorem bracket :
    correction 1.7428372 < log scale ∧ log scale < correction 1.74288 := by
  constructor
  · rw [correction,← log_div (by norm_num) (by norm_num)]
    have h := (quotient_tangent (1.7428372/(1.7428372-1)) (by norm_num)).2
    norm_num at h ⊢
    linarith only [h,window.1,log_two_lt_d9]
  · rw [correction,← log_div (by norm_num) (by norm_num)]
    have h := (quotient_tangent (1.74288/(1.74288-1)) (by norm_num)).1
    norm_num at h ⊢
    linarith only [h,window.2,log_two_gt_d9]
end
end Newman
#print axioms Newman.target_window
#print axioms Newman.bracket
