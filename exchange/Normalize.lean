import Uniform

/-! All three normalizations of the uniform asymptotic. -/
namespace VertexCost
noncomputable section
open Real Filter Topology HomotopyTypes.Blocks

def rho (a : ℝ) := exp (-correction a)
def ratio (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] :=
  (cost q d G:ℝ)/(d*x d G)

@[simp] theorem rho_one : rho 1 = 1 := by simp [rho]

theorem rho_formula {a : ℝ} (ha : 1 < a) : rho a = (1 - 1/a) ^ (a-1) := by
  have h : 0 < a := by linarith
  have h' : 0 < a-1 := by linarith
  rw [show 1-1/a = (a-1)/a by field_simp, rpow_def_of_pos (by positivity),
    log_div h'.ne' h.ne',rho,correction]
  congr 1; ring

theorem rho_limit : Tendsto rho atTop (𝓝 ((exp 1)⁻¹)) := by
  unfold rho
  simpa only [exp_neg] using corr_limit.neg.rexp

theorem rho_le {a : ℝ} (ha : 1 ≤ a) : rho a ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (corr_nonneg ha))

theorem factor (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G] :
    ratio q d G = ((cost q d G:ℝ)/(alpha d G*d))*rho (alpha d G) := by
  unfold ratio rho
  rw [← alpha_spec G d, phi_eq (alpha_ge G d),exp_neg]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Corollary 1.8(a), with relative error, including α = 1. -/
theorem relative (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
      ∀ q : Bool, |ratio q d G / rho (alpha d G) - 1| < ε := by
  filter_upwards [uniform_cost ε hε] with d h
  intro G _ _ _ q
  rw [factor,mul_div_cancel_right₀ _ (show rho (alpha d G) ≠ 0 from (exp_pos _).ne')]
  exact h G q

def values (q : Bool) (d : ℕ) : Set ℝ :=
  {t | ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G), t = ratio q d G}

theorem two_value (q : Bool) (d : ℕ) : ratio q d (ZMod 2) ∈ values q d :=
  ⟨ZMod 2,inferInstance,inferInstance,inferInstance,rfl⟩

theorem sup_bounds (q : Bool) {d : ℕ} (hd : 2 ≤ d) :
    (loss d)⁻¹ ≤ sSup (values q d) ∧ sSup (values q d) ≤ gain d := by
  have hu : ∀ b ∈ values q d, b ≤ gain d := by
    rintro b ⟨G,i,j,k,rfl⟩
    rw [factor]
    exact (mul_le_of_le_one_right (by
      have := alpha_ge G d
      have ha : 0 ≤ alpha d G := by linarith
      positivity) (rho_le (alpha_ge G d))).trans (two_sided G hd q).2
  refine ⟨le_trans ?_ (le_csSup ⟨gain d,hu⟩ (two_value q d)),csSup_le ⟨_,two_value q d⟩ hu⟩
  have hx : x d (ZMod 2) = 1 := by
    have h := log_pos (show (1:ℝ)<2 by norm_num)
    simp only [x,logSize,Nat.card_zmod,Nat.cast_ofNat,div_self h.ne',one_rpow]
  have ha : alpha d (ZMod 2) = 1 := by
    unfold alpha; rw [hx]; simpa using inverse_phi (le_refl (1:ℝ))
  rw [factor,show rho (alpha d (ZMod 2)) = 1 by rw [ha,rho_one],mul_one]
  exact (two_sided (ZMod 2) hd q).1

/-- Corollary 1.8(b), supremum over all nontrivial finite abelian groups. -/
theorem sup_ratio (q : Bool) : Tendsto (fun d => sSup (values q d)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' loss_limit gain_limit
    ((eventually_ge_atTop 2).mono fun _ hd => (sup_bounds q hd).1)
    ((eventually_ge_atTop 2).mono fun _ hd => (sup_bounds q hd).2)

/-- Corollary 1.8(c), simultaneous limit as d and x go to infinity. -/
theorem large_groups (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (X : ℝ), ∀ d ≥ D, ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
      X ≤ x d G → ∀ q : Bool, |ratio q d G - (exp 1)⁻¹| < ε := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp (uniform_cost (ε/2) (by positivity))
  obtain ⟨A,hA⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp rho_limit (ε/2) (by positivity))
  refine ⟨D,A*exp 1,?_⟩
  intro d hd G _ _ _ h q
  have ha := alpha_ge G d
  have hb : A ≤ alpha d G := by
    apply le_of_mul_le_mul_right _ (exp_pos 1)
    exact h.trans ((alpha_spec G d).symm.le.trans (phi_bounds ha).2)
  have hc := hA _ hb
  rw [Real.dist_eq] at hc
  have ht := hD d hd G q
  rw [factor]
  set r := (cost q d G:ℝ)/(alpha d G*d)
  set t := rho (alpha d G)
  rw [show r*t - (exp 1)⁻¹ = (r-1)*t + (t-(exp 1)⁻¹) by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_of_pos (show 0 < t from exp_pos _)]
  have hh : |r-1| * t ≤ |r-1| := mul_le_of_le_one_right (abs_nonneg _) (rho_le ha)
  linarith only [hh,hc,ht]

end
end VertexCost
#print axioms VertexCost.rho_formula
#print axioms VertexCost.relative
#print axioms VertexCost.sup_ratio
#print axioms VertexCost.large_groups
