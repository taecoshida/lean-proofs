module
public import Minima
@[expose] public section


/-! The uniform asymptotic and an explicit absolute constant. With
q = false we minimize among all complexes, with q = true among trees. -/
namespace VertexCost
noncomputable section
open Real Filter Topology HomotopyTypes.Blocks

def loss (d : ℕ) := (d:ℝ)^((d:ℝ)⁻¹)
def gain (d : ℕ) : ℝ := 1 + 420/√d
def cost (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] :=
  if q then tree d G else ordinary d G

theorem growth {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * phi b ≤ phi (a*b) := by
  have h := le_mul_of_one_le_left (by linarith : 0 ≤ b) ha
  rw [phi_eq hb,phi_eq (hb.trans h),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (corr_mono hb h)) (by linarith)

theorem loss_limit : Tendsto (fun d : ℕ => (loss d)⁻¹) atTop (𝓝 1) := by
  have h : Tendsto loss atTop (𝓝 1) := by
    have t := tendsto_exp_nhds_zero_nhds_one.comp
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    simp only [loss,Function.comp_apply, id_eq, div_eq_mul_inv, rpow_def_of_pos
      (show (0:ℝ) < d by positivity)]
  simpa using h.inv₀ one_ne_zero

theorem gain_limit : Tendsto gain atTop (𝓝 1) := by
  unfold gain
  simpa [Function.comp_def] using (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(420:ℝ))).div_atTop
      (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))))

variable {d n : ℕ} (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G]

theorem lower (hd : 2 ≤ d) (hn : admits d G n) : alpha d G*d ≤ loss d * n := by
  obtain ⟨hn',hb⟩ := vertex_lower_aux G hn
  have hd0 : 0 < d := by omega
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
  have hq : (1:ℝ) ≤ (n:ℝ)/d := (one_le_div (by positivity)).mpr (by exact_mod_cast (show d ≤ n by omega))
  have ht : 1 ≤ loss d := one_le_rpow hd1 (by positivity)
  have he : loss d ^ d = (d:ℝ) := rpow_inv_natCast_pow (by positivity) hd0.ne'
  have hf : phi (alpha d G) ≤ loss d * phi ((n:ℝ)/d) := by
    apply le_of_pow_le_pow_left₀ hd0.ne'
    · exact mul_nonneg (by linarith) (exp_pos _).le
    rw [alpha_pow G hd, mul_pow, he]
    exact hb.trans (mul_le_mul_of_nonneg_left (entropy hd0 (by omega : d ≤ n)).1 (by positivity))
  have h : alpha d G ≤ loss d * ((n:ℝ)/d) := by
    by_contra! hp
    exact (phi_strict (one_le_mul_of_one_le_of_one_le ht hq) hp).not_ge (hf.trans (growth ht hq))
  rw [← mul_div_assoc] at h
  exact (le_div_iff₀ (by positivity)).mp h

theorem two_sided (hd : 2 ≤ d) (q : Bool) :
    (loss d)⁻¹ ≤ (cost q d G:ℝ)/(alpha d G*d) ∧
    (cost q d G:ℝ)/(alpha d G*d) ≤ gain d := by
  obtain ⟨h,_,hle,hu⟩ := minima G hd
  have hd0 : 0 < d := by omega
  have ha : 0 < alpha d G := lt_of_lt_of_le zero_lt_one (alpha_ge G d)
  have hp : 0 < loss d := by unfold loss; positivity
  have h1 : ordinary d G ≤ cost q d G ∧ cost q d G ≤ tree d G := by
    cases q <;> simp [cost,hle]
  constructor
  · rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ hp]
    exact (lower G hd h).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h1.1) hp.le)
  · rw [div_le_iff₀ (by positivity)]
    refine ((Nat.cast_le.mpr h1.2).trans hu).trans (le_of_eq ?_)
    unfold gain
    have hs : (0:ℝ) < √d := by positivity
    field_simp; linarith only [sq_sqrt (show (0:ℝ) ≤ d by positivity)]

/-- Corollary 1.6 with C = 421. -/
theorem absolute_upper (hd : 2 ≤ d) : (tree d G:ℝ) ≤ 421*d*x d G := by
  have hx := (phi_bounds (alpha_ge G d)).1
  rw [alpha_spec] at hx
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hs : √d ≤ (d:ℝ) := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ d by positivity),sqrt_nonneg (d:ℝ)]
  refine (minima G hd).2.2.2.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs (zero_le_one.trans (alpha_ge G d)),
    mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) d)]

/-- Theorem 1.7. The threshold in d precedes the quantification over
groups and works simultaneously for both minimization problems. -/
theorem uniform_cost (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
      ∀ q : Bool, |(cost q d G:ℝ)/(alpha d G*d)-1| < ε := by
  filter_upwards [eventually_ge_atTop 2,
      loss_limit.eventually (lt_mem_nhds (show 1-ε < 1 by linarith)),
      gain_limit.eventually (gt_mem_nhds (show 1 < 1+ε by linarith))]
    with d hd hl hu
  intro A _ _ _ q
  obtain ⟨h₁,h₂⟩ := two_sided A hd q
  change 1-ε < (loss d)⁻¹ at hl
  change gain d < 1+ε at hu
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end
end VertexCost
#print axioms VertexCost.absolute_upper
#print axioms VertexCost.two_sided
#print axioms VertexCost.uniform_cost
