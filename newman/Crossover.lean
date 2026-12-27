import LogWindow
/-! Existence, uniqueness and a certified decimal interval for the
threshold in Remark 1.9. -/
open Real VertexCost
namespace Newman
noncomputable section

theorem corr_strict {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) : correction x < correction y := by
  rcases hx.eq_or_lt with rfl|h
  · rw [corr_one]
    exact lt_of_lt_of_le (sub_pos.mpr ((div_lt_one (by linarith)).mpr hxy)) (corr_bounds hxy.le).1
  have hx1 : 0 < x-1 := by linarith
  have hy1 : 0 < y-1 := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  let u := x/(x-1)
  let v := y/(y-1)
  have hu : 0 < u := div_pos hx0 hx1
  have hv : 0 < v := div_pos hy0 hy1
  have hne : u/v ≠ 1 := by
    rw [ne_eq,div_eq_one_iff_eq hv.ne']
    unfold u v
    rw [div_eq_div_iff hx1.ne' hy1.ne']
    intro e; linarith
  have h1 := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hu hv) hne) hx1
  rw [log_div hu.ne' hv.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hv) (sub_nonneg.mpr hxy.le)
  have h3 : (x-1)*(u/v-1) = (y-x)*(1-v⁻¹) := by
    unfold u v; field_simp; ring
  unfold correction
  rw [← log_div hx0.ne' hx1.ne',← log_div hy0.ne' hy1.ne']
  change (x-1)*log u < (y-1)*log v
  linarith only [h1,h2,h3]

theorem corr_cont : ContinuousOn correction (Set.Ici 1) := by
  have he : Set.EqOn correction (fun a => log (phi a) - log a) (Set.Ici 1) := by
    intro a ha
    have ha' : 1 ≤ a := ha
    simp only [phi_eq ha',log_mul (by linarith : a ≠ 0) (exp_pos _).ne',log_exp]
    ring
  exact ((phi_cont.continuousOn.log (fun x _ => (exp_pos _).ne')).sub
    (continuousOn_id.log (fun x hx => (zero_lt_one.trans_le (show 1 ≤ x from hx)).ne'))).congr he

theorem crossing :
    ∃ a ∈ Set.Icc (1.7428372:ℝ) 1.74288, correction a = log scale :=
  intermediate_value_Icc (by norm_num) (corr_cont.mono (fun _ hx => le_trans
    (by norm_num : (1:ℝ) ≤ 1.7428372) hx.1)) ⟨bracket.1.le,bracket.2.le⟩

def critical := crossing.choose
def threshold := phi critical
theorem critical_ge : 1 ≤ critical := le_trans (by norm_num : (1:ℝ) ≤ 1.7428372)
  crossing.choose_spec.1.1
theorem critical_eq : correction critical = log scale := crossing.choose_spec.2

theorem threshold_window : 3.2838 < threshold ∧ threshold < 3.2839 := by
  rw [threshold,phi_eq critical_ge,critical_eq,exp_log scale_pos]
  have hl : 1.7428372 ≤ critical := crossing.choose_spec.1.1
  have hu : critical ≤ 1.74288 := crossing.choose_spec.1.2
  have hl' := mul_le_mul_of_nonneg_right hl scale_pos.le
  have hu' := mul_le_mul_of_nonneg_right hu scale_pos.le
  constructor <;> linarith only [hl',hu',scale_window.1,scale_window.2]

theorem rho_strict {a b : ℝ} (ha : 1 ≤ a) (h : a < b) : rho b < rho a :=
  exp_lt_exp.mpr (neg_lt_neg (corr_strict ha h))

theorem critical_value : rho critical = target := by
  rw [rho,critical_eq,exp_neg,exp_log scale_pos,target]

theorem phi_iff {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : phi a < phi b ↔ a < b := by
  refine ⟨fun h => ?_,phi_strict ha⟩
  by_contra! he
  exact h.not_ge (he.eq_or_lt.elim (by rintro rfl; exact le_rfl)
    (fun h => (phi_strict hb h).le))

theorem threshold_iff {x : ℝ} (hx : 1 ≤ x) :
    (target < rho (invPhi x) ↔ x < threshold) ∧
    (rho (invPhi x) < target ↔ threshold < x) := by
  obtain ⟨ha,he⟩ := inverse hx
  rw [← critical_value,threshold,← he,inverse_phi ha,
    phi_iff ha critical_ge,phi_iff critical_ge ha]
  constructor
  · refine ⟨fun h => ?_,rho_strict ha⟩
    by_contra! hn
    exact h.not_ge (exp_le_exp.mpr (neg_le_neg (corr_mono critical_ge hn)))
  · refine ⟨fun h => ?_,rho_strict critical_ge⟩
    by_contra! hn
    exact h.not_ge (exp_le_exp.mpr (neg_le_neg (corr_mono ha hn)))
end
end Newman
#print axioms Newman.corr_strict
#print axioms Newman.threshold_window
#print axioms Newman.threshold_iff
