module
public import UniformTrack
@[expose] public section

open Finset HomotopyTypes HomotopyTypes.Blocks
namespace Registers
noncomputable section

def w (m : ℕ) := m + 20
def threshold (m : ℕ) := 32 * w m ^ 2 + 4
def price (m : ℕ) := 10000 * (w m:ℝ)^4 * 4^(w m)
def steps (m : ℕ) := 100 * ((m:ℝ)+1)
def constant (m : ℕ) := min (1 / (2:ℝ)^threshold m) (1 / (price m * steps m))

theorem price_pos (m : ℕ) : 0 < price m := by unfold price w; positivity
theorem steps_pos (m : ℕ) : 0 < steps m := by unfold steps; positivity
theorem positive (m : ℕ) : 0 < constant m := by
  rw [constant,lt_min_iff]
  exact ⟨by positivity,div_pos one_pos (mul_pos (price_pos m) (steps_pos m))⟩

theorem program_space {n d : ℕ} (m : ℕ) {B : ℝ}
    (hd : 2 ≤ d) (hn : d+4 ≤ n) (hB : 1 ≤ B)
    (hs : B ≤ constant m * (n-2).choose d) :
    ∃ N : ℕ, Space n (min d (n-d-2)) (w m) N ∧
      100 * ((m:ℝ)+1) * B ≤ N := by
  have hle := mul_le_mul_of_nonneg_right
    (show constant m ≤ 1/(2:ℝ)^threshold m from min_le_left _ _)
    (Nat.cast_nonneg (α:=ℝ) ((n-2).choose d))
  have h1 := (hB.trans hs).trans hle
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),one_mul] at h1
  have h₂ : 2^threshold m ≤ (n-2).choose d := by exact_mod_cast h1
  have ht : threshold m ≤ n := by
    have he := h₂.trans (Nat.choose_le_two_pow _ _)
    by_contra! hn'
    exact he.not_gt (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨N,_,hN,hc⟩ := capacity (by unfold w; omega : 8 ≤ w m) ht hd hn
  refine ⟨N,hN,le_trans ?_ hc⟩
  have h := hs.trans (mul_le_mul_of_nonneg_right
    (show constant m ≤ 1/(price m * steps m) from min_le_right _ _) (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (mul_pos (price_pos m) (steps_pos m))] at h
  change steps m * B ≤ _ / price m
  rw [le_div_iff₀ (price_pos m)]
  linarith only [h]
#print axioms positive
#print axioms program_space
end
end Registers
