module
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic
@[expose] public section


/-! The entropy function in the uniform vertex bound.
Using exp and log specifies the continuous value at one. -/
namespace VertexCost
noncomputable section
open Real Filter Topology

def correction (x : ℝ) := (x-1) * (log x - log (x-1))
def phi (x : ℝ) := exp (x*log x - (x-1)*log (x-1))

theorem phi_cont : Continuous phi := by unfold phi; fun_prop

theorem phi_formula {x : ℝ} (hx : 1 < x) : phi x = x ^ x / (x-1) ^ (x-1) := by
  rw [phi,Real.rpow_def_of_pos (by linarith : 0 < x),
    Real.rpow_def_of_pos (by linarith : 0 < x-1),exp_sub,mul_comm x,mul_comm (x-1)]

@[simp] theorem phi_one : phi 1 = 1 := by simp [phi]
@[simp] theorem corr_one : correction 1 = 0 := by simp [correction]
theorem phi_eq {x : ℝ} (hx : 1 ≤ x) : phi x = x * exp (correction x) := by
  unfold phi correction
  rw [show x * log x - (x-1)*log (x-1) = log x + (x-1)*(log x - log (x-1)) by ring,
      exp_add,exp_log (by linarith)]

theorem corr_bounds {x : ℝ} (hx : 1 ≤ x) :
    1 - 1/x ≤ correction x ∧ correction x ≤ 1 := by
  rcases hx.eq_or_lt with rfl|h
  · norm_num
  have hx1 : 0 < x-1 := by linarith
  have hx0 : 0 < x := by linarith
  unfold correction
  rw [← log_div hx0.ne' hx1.ne']
  have hp := div_pos hx0 hx1
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) hx1.le)
    rw [inv_div]
    apply le_of_eq; field_simp; ring
  · refine le_trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hx1.le) ?_
    apply le_of_eq; field_simp; ring

theorem corr_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ correction x :=
  le_trans (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hx)) (corr_bounds hx).1

theorem corr_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : correction x ≤ correction y := by
  rcases hx.eq_or_lt with rfl|h
  · rw [corr_one]; exact corr_nonneg hxy
  have hx1 : 0 < x-1 := by linarith
  have hy1 : 0 < y-1 := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  let u := x/(x-1)
  let v := y/(y-1)
  have hu : 0 < u := div_pos hx0 hx1
  have hv : 0 < v := div_pos hy0 hy1
  have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu hv)) hx1.le
  rw [log_div hu.ne' hv.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hv) (sub_nonneg.mpr hxy)
  have h3 : (x-1)*(u/v-1) = (y-x)*(1-v⁻¹) := by
    unfold u v; field_simp; ring
  unfold correction
  rw [← log_div hx0.ne' hx1.ne',← log_div hy0.ne' hy1.ne']
  change (x-1)*log u ≤ (y-1)*log v
  linarith only [h1,h2,h3]

theorem phi_bounds {x : ℝ} (hx : 1 ≤ x) : x ≤ phi x ∧ phi x ≤ x * exp 1 := by
  rw [phi_eq hx]
  constructor
  · exact le_mul_of_one_le_right (by linarith) (one_le_exp (corr_nonneg hx))
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (corr_bounds hx).2) (by linarith)

theorem phi_strict {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) : phi x < phi y := by
  rw [phi_eq hx,phi_eq (hx.trans hxy.le)]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hxy (exp_le_exp.mpr (corr_mono hx hxy.le))
    (by positivity) (exp_pos _)

theorem phi_surj {x : ℝ} (hx : 1 ≤ x) : ∃ a, 1 ≤ a ∧ phi a = x := by
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc hx phi_cont.continuousOn
    (show x ∈ Set.Icc (phi 1) (phi x) from ⟨by simpa, (phi_bounds hx).1⟩)
  exact ⟨a,ha.1,e⟩

open Classical in
def invPhi (x : ℝ) := if h : 1 ≤ x then (phi_surj h).choose else 1

theorem inverse {x : ℝ} (hx : 1 ≤ x) : 1 ≤ invPhi x ∧ phi (invPhi x) = x := by
  unfold invPhi; rw [dite_eq_left hx]; exact (phi_surj hx).choose_spec

theorem inverse_phi {a : ℝ} (ha : 1 ≤ a) : invPhi (phi a) = a := by
  obtain ⟨h,e⟩ := inverse (ha.trans (phi_bounds ha).1)
  rcases lt_trichotomy (invPhi (phi a)) a with h'|e'|h'
  · exact absurd e (phi_strict h h').ne
  · exact e'
  · exact absurd e.symm (phi_strict ha h').ne

theorem corr_limit : Tendsto correction atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1-1/x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_nhds.div_atTop
      (f := fun _ : ℝ => (1:ℝ)) tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    (eventually_atTop.2 ⟨1,fun _ h => (corr_bounds h).1⟩)
    (eventually_atTop.2 ⟨1,fun _ h => (corr_bounds h).2⟩)

end
end VertexCost
#print axioms VertexCost.inverse
#print axioms VertexCost.inverse_phi
