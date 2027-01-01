module
public import Elementary
public import Uniform
@[expose] public section


/-! A pointwise version of the lower liminf estimate in Section 4. -/
namespace VertexCost
noncomputable section
open Real HomotopyTypes.Blocks

def density (d : ℕ) : ℝ := 1 - RankGap.alpha (d+1)
theorem density_pos (d : ℕ) : 0 < density d := by
  unfold density RankGap.alpha; split_ifs <;> norm_num

def base (d : ℕ) := ((d.factorial:ℝ)/density d)^((d:ℝ)⁻¹)

theorem elementary_normalized (q : Bool) {d : ℕ} (hd : 6 ≤ d) (r : ℕ) [NeZero r] :
    base d ≤ (cost q d (Fin r → ZMod 2):ℝ) / x d (Fin r → ZMod 2) := by
  let n := cost q d (Fin r → ZMod 2)
  have hsize : logSize (Fin r → ZMod 2) = r := by
    rw [logSize,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      Nat.cast_pow,Nat.cast_ofNat,log_pow,mul_div_cancel_right₀ _ (log_pos (by norm_num)).ne']
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  have hp := density_pos d
  have h : (r:ℝ) ≤ density d * (n-1).choose d := by
    obtain ⟨ho,ht⟩ := elementary_minima hd 2 r
    cases q
    · exact ho
    · exact ht
  have hn : (d.factorial:ℝ) * (n-1).choose d ≤ (n:ℝ)^d := by
    exact_mod_cast (show d.factorial * (n-1).choose d ≤ n^d by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
  have ht : (d.factorial:ℝ) / density d * r ≤ (n:ℝ)^d := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d.factorial),
      mul_le_mul_of_nonneg_right hn hp.le]
  rw [x,hsize,le_div_iff₀ (by positivity),base,← mul_rpow (by positivity) hr.le]
  exact (rpow_le_rpow (by positivity) ht (by positivity)).trans
    (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega : d ≠ 0)).le

end
end VertexCost
#print axioms VertexCost.elementary_normalized
