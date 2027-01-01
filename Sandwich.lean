module
public import SharpAverage
public import MaximumTree
public import LargeGroups
@[expose] public section


/-! Exact finite bounds for maximum torsion. -/
open Finset HomotopyTypes Real
namespace Kalai
noncomputable section
variable {n d : ℕ}

theorem sandwich_sq (hd : 1 ≤ d) (hn : d+1 ≤ n) :
    n ^ ((n-2).choose d) ≤ ((n.choose (d+1)).choose ((n-1).choose d)) * (maximumOrder d n)^2 ∧
    (maximumOrder d n)^2 ≤ n ^ ((n-2).choose d) ∧
    (maximumOrder d n)^2 ≤ (d+1)^((n-1).choose d) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨c,hc,he⟩ := maximum_minor (n:=n) d
  have hm : (M (Fin n) d).det = (n:ℤ)^((n-2).choose d) := by
    rw [gram_det _ _ (by simpa using hn) (by rw [Fintype.card_fin]; omega),Fintype.card_fin]
  refine ⟨?_,?_,?_⟩
  · have h := sharp_average (A (Fin n) d) ((maximumOrder d n:ℤ)^2) (by
      intro t
      change (minor t).det ^ 2 ≤ _
      by_cases h : (minor t).det = 0
      · rw [h]; norm_num
      have hh := le_maximum (faces t) d
      rw [torsion_order t h] at hh
      rw [← Int.natAbs_sq]
      exact_mod_cast Nat.pow_le_pow_left hh 2)
    change (M (Fin n) d).det ≤ _ at h
    rw [hm,row_count,col_count,Fintype.card_fin] at h
    exact_mod_cast h
  · have h := one_minor (A (Fin n) d) c hc
    change (minor c).det ^ 2 ≤ (M (Fin n) d).det at h
    rw [hm,← Int.natAbs_sq,he] at h
    exact_mod_cast h
  · have h := (torsion_square (faces c) d).2
    rw [torsion_order c hc,he,Fintype.card_fin] at h
    exact_mod_cast h

def maxLog (d n : ℕ) := log (maximumOrder d n) / log 2
def density (d n : ℕ) := maxLog d n / ((n-1).choose d)

theorem sandwich (hd : 1 ≤ d) (hn : d+1 ≤ n) :
    ((((n-2).choose d:ℝ) * log n) - log ((n.choose (d+1)).choose ((n-1).choose d))) /
      (2 * log 2) ≤ maxLog d n ∧
    maxLog d n ≤ ((n-2).choose d:ℝ) * log n / (2 * log 2) ∧
    density d n ≤ log ((d+1:ℕ):ℝ) / (2 * log 2) := by
  have : NeZero n := ⟨by omega⟩
  have hp := max_positive (n:=n) d
  have hr : 0 < ((n-1).choose d:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d ≤ n-1)
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨h1,hu,hb⟩ := sandwich_sq hd hn
  have hC := Nat.pos_of_mul_pos_right ((pow_pos (show 0 < n by omega) _).trans_le h1)
  have h1' : (n:ℝ) ^ ((n-2).choose d) ≤
      (((n.choose (d+1)).choose ((n-1).choose d)):ℝ) * (maximumOrder d n:ℝ)^2 := by exact_mod_cast h1
  have hu' : (maximumOrder d n:ℝ)^2 ≤ (n:ℝ)^((n-2).choose d) := by exact_mod_cast hu
  have hb' : (maximumOrder d n:ℝ)^2 ≤ ((d+1:ℕ):ℝ)^((n-1).choose d) := by exact_mod_cast hb
  have hn0 : 0 < n := by omega
  have ht := log_le_log (by positivity) h1'
  have hv := log_le_log (by positivity) hu'
  have hw := log_le_log (by positivity) hb'
  rw [log_mul (by positivity) (by positivity)] at ht
  simp only [log_pow,Nat.cast_ofNat] at ht hv hw
  unfold density maxLog
  constructor
  · rw [div_le_div_iff₀ (by positivity) h2]
    nlinarith only [mul_le_mul_of_nonneg_right ht h2.le]
  constructor
  · rw [div_le_div_iff₀ h2 (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hv h2.le]
  · rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hw h2.le]
end
end Kalai
#print axioms Kalai.sandwich_sq
#print axioms Kalai.sandwich
