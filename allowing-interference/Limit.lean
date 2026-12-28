import Build

/-! The limit in the growth question, deduced from the two-rate proof alone. -/
open Filter Topology Asymptotics VertexCounting

namespace N

theorem double_log_limit :
    Tendsto (fun n : ℕ =>
      (Real.log (Real.log (h n) / Real.log 2) / Real.log 2) / (n : ℝ))
      atTop (𝓝 (1 : ℝ)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
    (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto hn
  have err : Tendsto (fun n : ℕ => VertexCounting.residual h n / (n : ℝ)) atTop (𝓝 0) :=
    (neon.2.2.trans_isLittleO small).tendsto_div_nhds_zero
  have logs : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have key := err.add (one.sub
    ((logs.div_const (Real.log 2)).div_const 2))
  simp only [zero_div, sub_zero, zero_add] at key
  apply key.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn'
  have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change (Real.log (VertexCounting.bits (h n)) / Real.log 2 -
    ((n : ℝ) - VertexCounting.bits n / 2)) / (n : ℝ) +
    (1 - Real.log (n : ℝ) / (n : ℝ) / Real.log 2 / 2) = _
  rw [sub_div, sub_div (n : ℝ), div_self nz]
  unfold VertexCounting.bits
  ring

end N

#check N.double_log_limit
#print axioms N.double_log_limit
