import Statement
/-! Consequence (d) of Remark 1.9 from the unconditional counting theorem. -/
open Real Filter Topology VertexCounting
namespace Newman

theorem log_consequence :
    Tendsto (fun n : ℕ => log (log (h n) / log 2) / log 2 / n) atTop (𝓝 1) := by
  have hb := paper_via_singular.2.2.2
  obtain ⟨C,hC⟩ := hb
  let r := fun n : ℕ => log (log (h n) / log 2) / log 2 - ((n:ℝ) - log n / log 2 / 2)
  have hr : ∀ᶠ n in atTop, |r n| ≤ C := by
    filter_upwards [hC.bound] with n hn
    simpa [r,Real.norm_eq_abs] using hn
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h0 := (tendsto_const_nhds (x:=C)).div_atTop ht
  have h1 : Tendsto (fun n : ℕ => r n / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun n : ℕ => -C / n) atTop (𝓝 0) from
        (tendsto_const_nhds (x:=-C)).div_atTop ht) h0
    · exact hr.mono fun n hn => div_le_div_of_nonneg_right (abs_le.mp hn).1 (by positivity)
    · exact hr.mono fun n hn => div_le_div_of_nonneg_right (abs_le.mp hn).2 (by positivity)
  have h2 := (((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).div_const
    (log 2)).div_const 2)
  have h3 := (h1.add (tendsto_const_nhds (x:=(1:ℝ)))).sub h2
  rw [zero_div,zero_div,zero_add,sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [r,Function.comp_apply,id_eq]
  have hlog := log_pos (by norm_num : (1:ℝ)<2)
  field_simp
  ring
end Newman
#print axioms Newman.log_consequence
