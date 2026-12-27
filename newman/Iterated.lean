import UniformReading
import NoLimit

/-! First take the upper limit over the group order, then let d grow. -/
open Real Filter Topology VertexCost Kalai HomotopyTypes.Blocks
namespace Newman
noncomputable section
def naturalRatio (q : Bool) (d : ℕ) (G : GroupSample) :=
  (cost q d G.carrier:ℝ) / (d * (log (Nat.card G.carrier)) ^ ((d:ℝ)⁻¹))
def upperLimit (q : Bool) (d : ℕ) := limsup (naturalRatio q d) byOrder

theorem nonempty_order : byOrder.NeBot := by
  refine ⟨fun he => ?_⟩
  have h := often_slow false (show 6 ≤ 6 from le_rfl)
  rw [he] at h
  exact h (by simp)

theorem to_base_two (q : Bool) (d : ℕ) (G : GroupSample) :
    naturalRatio q d G = ratio q d G.carrier / baseChange d := by
  rw [naturalRatio,base_eq,ratio,div_div,mul_assoc]

theorem order_x {d : ℕ} (hd : 0 < d) :
    Tendsto (fun G : GroupSample => x d G.carrier) byOrder atTop := by
  have hc : Tendsto (fun G : GroupSample => Nat.card G.carrier) byOrder atTop := tendsto_comap
  have ht := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hc)
  exact (tendsto_rpow_atTop (by positivity : 0 < (d:ℝ)⁻¹)).comp
    (ht.atTop_div_const (log_pos (by norm_num : (1:ℝ)<2)))

theorem uniform_order_bound (q : Bool) {d : ℕ} (hd : 2 ≤ d) :
    IsBoundedUnder (· ≤ ·) byOrder (naturalRatio q d) := by
  apply isBoundedUnder_of_eventually_le (a:=gain d / baseChange d)
  apply Eventually.of_forall
  intro G
  rw [to_base_two]
  refine div_le_div_of_nonneg_right ((enclose G.carrier q hd).2.trans ?_) (base_pos d).le
  exact mul_le_of_le_one_right (by unfold gain; positivity) (rho_le (alpha_ge _ _))

theorem order_interval (q : Bool) {d : ℕ} (hd : 2 ≤ d) (a b : ℝ)
    (hb : ∀ᶠ G : GroupSample in byOrder, a ≤ naturalRatio q d G ∧ naturalRatio q d G ≤ b) :
    a ≤ upperLimit q d ∧ upperLimit q d ≤ b := by
  have := nonempty_order
  have hu := uniform_order_bound q hd
  have hl := isBoundedUnder_of_eventually_ge (hb.mono (fun _ h => h.1))
  exact ⟨le_limsup_of_frequently_le (hb.mono (fun _ h => h.1)).frequently hu,
    limsup_le_of_le hl.isCoboundedUnder_le (hb.mono (fun _ h => h.2))⟩

theorem rescaled_limit (q : Bool) :
    Tendsto (fun d => upperLimit q d * baseChange d) atTop (𝓝 ((exp 1)⁻¹)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨D,X,h⟩ := large_groups (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 2] with d hd hd'
  have hb := base_pos d
  have hh := order_interval q hd' (((exp 1)⁻¹-ε/2) / baseChange d)
    (((exp 1)⁻¹+ε/2) / baseChange d) (by
      filter_upwards [(order_x (d:=d) (by omega)).eventually (eventually_ge_atTop X)] with G hG
      rw [to_base_two]
      have ht := abs_lt.mp (h d hd G.carrier hG q)
      exact ⟨div_le_div_of_nonneg_right (by linarith) hb.le,
        div_le_div_of_nonneg_right (by linarith) hb.le⟩)
  rw [div_le_iff₀ hb,le_div_iff₀ hb] at hh
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem iterated (q : Bool) : Tendsto (upperLimit q) atTop (𝓝 ((exp 1)⁻¹)) := by
  have h := (rescaled_limit q).div base_limit one_ne_zero
  rw [div_one] at h
  exact h.congr (fun d => mul_div_cancel_right₀ _ (base_pos d).ne')

theorem strict_improvement (q : Bool) : ∀ᶠ d : ℕ in atTop, upperLimit q d < target := by
  apply (iterated q).eventually_lt_const
  rw [target,inv_lt_inv₀ (exp_pos 1) scale_pos]
  linarith [scale_window.2,exp_one_gt_d9]
end
end Newman
#print axioms Newman.order_interval
#print axioms Newman.iterated
#print axioms Newman.strict_improvement
