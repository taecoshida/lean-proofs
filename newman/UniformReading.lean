import Reading

/-! The quantifiers in the uniform and fixed-group readings. -/
open Real Filter Topology VertexCost
namespace Newman
noncomputable section

theorem below {b : ℝ} (hb : 1 ≤ b) (h : b < threshold)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
      x d G ≤ b → ∀ q : Bool, ¬ proposal q d G (e d) := by
  have h1 := (threshold_iff hb).1.mpr h
  have h2 := loss_limit.mul_const (rho (invPhi b))
  rw [one_mul] at h2
  filter_upwards [eventually_ge_atTop 2,
    (coefficient_limit e he).eventually_lt h2 h1] with d hd hh
  intro G _ _ _ hx q
  rw [proposal_iff G q (by omega),not_le]
  refine hh.trans_le (le_trans ?_ (enclose G q hd).1)
  have hl : 0 < loss d := rpow_pos_of_pos (by exact_mod_cast (show 0 < d by omega)) _
  exact mul_le_mul_of_nonneg_left (rho_mono (alpha_ge G d) (inv_mono (x_ge G d) hx)) (by positivity)

theorem fixed_failure (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G]
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop, ∀ q : Bool, ¬ proposal q d G (e d) := by
  filter_upwards [below (by norm_num : (1:ℝ) ≤ 2) (by linarith [threshold_window.1]) e he,
    (fixed_x G).eventually_lt_const (by norm_num : (1:ℝ)<2)] with d hh hx
  exact hh G hx.le

theorem varying_failure (G : ℕ → Type) [∀ d, AddCommGroup (G d)]
    [∀ d, Finite (G d)] [∀ d, Nontrivial (G d)]
    {t : ℝ} (ht : t < threshold) (hx : Tendsto (fun d => x d (G d)) atTop (𝓝 t))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop, ∀ q : Bool, ¬ proposal q d (G d) (e d) := by
  have ht' := ge_of_tendsto hx (Eventually.of_forall (fun d => x_ge (G d) d))
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  filter_upwards [below (ht'.trans hb.le) hb' e he,hx.eventually_lt_const hb] with d hh hu
  exact hh (G d) hu.le

def allowance (d : ℕ) := gain d / baseChange d - 1

theorem allowance_limit : Tendsto allowance atTop (𝓝 0) := by
  unfold allowance
  simpa using (gain_limit.div base_limit one_ne_zero).sub_const 1

theorem at_or_above {d : ℕ} (hd : 2 ≤ d) (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G]
    (hx : threshold ≤ x d G) (q : Bool) : proposal q d G (allowance d) := by
  rw [proposal_iff G q (by omega)]
  have hl : 0 ≤ gain d := by unfold gain; positivity
  have hr : rho (alpha d G) ≤ target := by
    exact le_of_not_gt fun h => ((threshold_iff (x_ge G d)).1.mp h).not_ge hx
  refine (enclose G q hd).2.trans ((mul_le_mul_of_nonneg_left hr hl).trans_eq ?_)
  unfold allowance
  have := base_pos d
  field_simp
  ring

theorem above {b : ℝ} (hb : threshold < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
      b ≤ x d G → ∀ q : Bool, proposal q d G 0 := by
  have h0 : 1 ≤ b := by linarith [threshold_window.1]
  have h1 := (threshold_iff h0).2.mpr hb
  have h2 := gain_limit.mul_const (rho (invPhi b))
  rw [one_mul] at h2
  filter_upwards [eventually_ge_atTop 2,
    h2.eventually_lt (coefficient_limit (fun _ => 0) tendsto_const_nhds) h1] with d hd hh
  intro G _ _ _ hx q
  rw [proposal_iff G q (by omega)]
  have hl : 0 ≤ gain d := by unfold gain; positivity
  exact (enclose G q hd).2.trans ((mul_le_mul_of_nonneg_left
    (rho_mono (inverse h0).1 (inv_mono h0 hx)) hl).trans hh.le)
end
end Newman
#print axioms Newman.below
#print axioms Newman.fixed_failure
#print axioms Newman.varying_failure
#print axioms Newman.allowance_limit
#print axioms Newman.at_or_above
#print axioms Newman.above
