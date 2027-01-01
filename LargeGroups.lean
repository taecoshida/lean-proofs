module
public import LogDensity
@[expose] public section

/-! At every sufficiently large vertex count the lower density
can be taken above any prescribed positive constant below L. -/
open Real Filter Topology HomotopyTypes HomotopyTypes.Blocks VertexCost
namespace Kalai
noncomputable section

theorem err_limit (d : ℕ) : Tendsto (err d) atTop (𝓝 0) := by
  have h := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h1 : Tendsto (fun n : ℕ => 1 - 1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have h2 : Tendsto (fun n : ℕ => log n / ((n:ℝ)-1)) atTop (𝓝 0) := by
    have h3 := h.div h1 one_ne_zero
    rw [zero_div] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp only [Pi.div_apply,Function.comp_apply,id_eq]
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hs : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
    rw [show 1 - 1/(n:ℝ) = (n-1)/(n:ℝ) by field_simp]
    field_simp
  unfold err
  simpa using ((tendsto_const_nhds (x:=(d:ℝ))).mul h2).div_const (2 * log 2)

theorem density_eventually (d : ℕ) {a : ℝ} (ha : 0 < a) (hlt : a < L d) :
    ∀ᶠ n : ℕ in atTop, a * (n:ℝ)^d ≤ (d.factorial:ℝ) * ((n-1).choose d) * (L d - err d n) := by
  have hx : Tendsto (fun n : ℕ => 1 - (d:ℝ)/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=(d:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hy : Tendsto (fun n : ℕ => L d - err d n) atTop (𝓝 (L d)) := by
    simpa using (tendsto_const_nhds (x:=L d)).sub (err_limit d)
  have ht := (hx.pow d).mul hy
  rw [one_pow,one_mul] at ht
  filter_upwards [ht.eventually (Ioi_mem_nhds hlt),hy.eventually (Ioi_mem_nhds (ha.trans hlt)),
    eventually_gt_atTop d] with n hn hp hnd
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ)^d * (1 - (d:ℝ)/n)^d = ((n-d:ℕ):ℝ)^d := by
    rw [← mul_pow,Nat.cast_sub hnd.le,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity)]
  have hc : ((n-d:ℕ):ℝ)^d ≤ (d.factorial:ℝ) * (n-1).choose d := by
    have hh := Nat.pow_sub_le_descFactorial (n-1) d
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.descFactorial_eq_factorial_mul_choose] at hh
    exact_mod_cast hh
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_lt hn) (by positivity : 0 ≤ (n:ℝ)^d)) ?_
  rw [← mul_assoc,he]
  exact mul_le_mul_of_nonneg_right hc (le_of_lt hp)

theorem dense_trees {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) (hlt : a < L d) :
    ∀ᶠ n : ℕ in atTop, ∃ T : Set (Finset (Fin n)), treeAt d (Homology T d) n ∧
      0 < Nat.card (Homology T d) ∧ a * (n:ℝ)^d ≤ d.factorial * logSize (Homology T d) := by
  filter_upwards [eventually_ge_atTop (d+1),density_eventually d ha hlt] with n hn h
  obtain ⟨T,ht,hp,hh⟩ := big_tree hd hn
  refine ⟨T,ht,hp,h.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_density hd hn hp hh) (Nat.cast_nonneg _)
end
end Kalai
#print axioms Kalai.dense_trees
