import Crossover

/-! Keep track of the logarithm base in the proposed upper bound. -/
open Real Filter Topology VertexCost HomotopyTypes.Blocks
namespace Newman
noncomputable section
def baseChange (d : ℕ) := log 2 ^ ((d:ℝ)⁻¹)
def proposal (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] (err : ℝ) :=
  (cost q d G:ℝ) ≤ (1+err) * ((d:ℝ)/(exp 1 * log 2)) *
    (log (Nat.card G)) ^ ((d:ℝ)⁻¹)

theorem base_pos (d : ℕ) : 0 < baseChange d :=
  rpow_pos_of_pos (log_pos (by norm_num)) _

theorem roots_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun d : ℕ => t ^ ((d:ℝ)⁻¹)) atTop (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  simpa using (tendsto_const_nhds (x:=t)).rpow h (Or.inl ht.ne')

theorem base_limit : Tendsto baseChange atTop (𝓝 1) :=
  roots_limit (log_pos (by norm_num))

theorem rho_mono {a b : ℝ} (ha : 1 ≤ a) (h : a ≤ b) : rho b ≤ rho a :=
  exp_le_exp.mpr (neg_le_neg (corr_mono ha h))

theorem inv_mono {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) : invPhi x ≤ invPhi y := by
  by_contra! hh
  have h' := phi_strict (inverse (hx.trans h)).1 hh
  rw [(inverse hx).2,(inverse (hx.trans h)).2] at h'
  exact h.not_gt h'

theorem coefficient_limit (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun d => (1+e d)*target*baseChange d) atTop (𝓝 target) := by
  simpa using (((tendsto_const_nhds (x:=(1:ℝ))).add he).mul_const target).mul base_limit

variable (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G] {d : ℕ}
omit [AddCommGroup G] in
theorem base_eq (d : ℕ) : (log (Nat.card G)) ^ ((d:ℝ)⁻¹) = x d G * baseChange d := by
  have h : 0 ≤ logSize G := zero_le_one.trans (size_ge G)
  rw [x,baseChange,← mul_rpow h (log_pos (by norm_num : (1:ℝ)<2)).le,
    logSize,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem proposal_iff (q : Bool) (hd : 0 < d) (e : ℝ) :
    proposal q d G e ↔ ratio q d G ≤ (1+e) * target * baseChange d := by
  have hx := zero_lt_one.trans_le (x_ge G d)
  rw [proposal,ratio,div_le_iff₀ (by positivity),base_eq G,target,scale]
  ring_nf

theorem enclose (q : Bool) (hd : 2 ≤ d) :
    (loss d)⁻¹ * rho (alpha d G) ≤ ratio q d G ∧
      ratio q d G ≤ gain d * rho (alpha d G) := by
  rw [factor]
  have h : 0 ≤ rho (alpha d G) := (exp_pos _).le
  exact ⟨mul_le_mul_of_nonneg_right (two_sided G hd q).1 h,
    mul_le_mul_of_nonneg_right (two_sided G hd q).2 h⟩

omit [AddCommGroup G] in
theorem fixed_x : Tendsto (fun d => x d G) atTop (𝓝 1) :=
  roots_limit (zero_lt_one.trans_le (size_ge G))
end
end Newman
#print axioms Newman.base_limit
#print axioms Newman.proposal_iff
#print axioms Newman.enclose
