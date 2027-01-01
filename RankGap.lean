module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public section


/-!
2612.08097v1. Exact separation in all dimensions d ≥ 6. The proof at d = 6
uses the tangent bound on log at 2^14 / 7^5. The rational pivot calculations
are separate from the probabilistic proof of the matrix rank inequality.
-/

namespace RankGap
noncomputable section
open Real

def alpha (s : ℕ) : ℝ :=
  if s = 7 then 1271/4000 else if s = 8 then 76627/291720 else
  if s = 9 then 1/5 else if s = 10 then 2/11 else 0

private theorem tangent (s a b : ℕ) (hs : 0 < s) :
    (b : ℝ) * log 2 - a * log s ≤ 2^b / (s : ℝ)^a - 1 := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)^b / (s : ℝ)^a by positivity)
  rwa [log_div (by positivity) (by positivity), log_pow, log_pow] at h

theorem borderline : 1 + (2729 / 2000 : ℝ) * log 2 < log 7 := by
  have h := tangent 7 5 14 (by decide)
  norm_num at h
  linarith only [h, log_two_gt_d9]

theorem separation (d : ℕ) (hd : 6 ≤ d) :
    1 - alpha (d+1) < log (((d+1 : ℕ) : ℝ) / exp 1) / (2 * log 2) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  apply (lt_div_iff₀ (by positivity : 0 < 2 * log 2)).mpr
  by_cases hh : 10 ≤ d
  · have h : (4:ℝ) < ((d+1 : ℕ) : ℝ) / exp 1 := by
      apply (lt_div_iff₀ (exp_pos 1)).mpr
      have h' : (11:ℝ) ≤ ((d+1 : ℕ) : ℝ) := by exact_mod_cast (show 11 ≤ d+1 by omega)
      linarith only [h', exp_one_lt_d9]
    have hl := log_lt_log (by norm_num : (0:ℝ) < 4) h
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow] at hl
    have e : alpha (d+1) = 0 := by unfold alpha; split_ifs <;> first | rfl | omega
    simpa [e] using hl
  rw [log_div (by positivity) (exp_pos 1).ne', log_exp]
  have up : d ≤ 9 := by omega
  interval_cases d
  · norm_num [alpha]
    linarith only [borderline]
  · have h := tangent 8 1 3 (by decide)
    norm_num [alpha] at h ⊢
    linarith only [h, log_two_gt_d9]
  · have h := tangent 9 1 3 (by decide)
    norm_num [alpha] at h ⊢
    linarith only [h, log_two_gt_d9]
  · have h := tangent 10 1 3 (by decide)
    norm_num [alpha] at h ⊢
    linarith only [h, log_two_gt_d9]

def failure (t : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => failure t k * ((t-1)*(k+1)) / (1+(t-1)*(k+1))

def g (s : ℕ) (t : ℚ) := t / s * (1 - failure t s)
def chord (t x : ℚ) := 1/t + (x-1) * (1 - failure t 7 - 1/t) / 6

theorem pivot_values :
    chord 4 (12/5) = 138829/434720 ∧
    chord 5 (96/25) = 11555183/36050625 ∧
    (15*g 7 4 + 9*g 7 5 + g 7 6)/25 = 277149662323/872002131000 ∧
    g 8 3 = 76627/291720 ∧ g 9 2 = 1/5 ∧ g 10 2 = 2/11 := by
  norm_num [chord, g, failure]

theorem seven_rows (x y : ℚ) :
    (3/5 ≤ x ∧ 1271/4000 < chord 4 (4*x)) ∨
    (x < 3/5 ∧ y < 1/25 ∧ 1271/4000 < chord 5 (4*(1-y))) ∨
    (x < 3/5 ∧ 1/25 ≤ y ∧
      1271/4000 < g 7 5 + x*(g 7 4 - g 7 5) + y*(g 7 6 - g 7 5)) := by
  rcases le_or_gt (3/5) x with hx | hx
  · left
    exact ⟨hx, by norm_num [chord, failure]; linarith⟩
  right
  rcases lt_or_ge y (1/25) with hy | hy
  · left
    exact ⟨hx, hy, by norm_num [chord, failure]; linarith⟩
  · right
    exact ⟨hx, hy, by norm_num [g, failure]; linarith⟩
end
end RankGap
#print axioms RankGap.separation
#print axioms RankGap.pivot_values
#print axioms RankGap.seven_rows
