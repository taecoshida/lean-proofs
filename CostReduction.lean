module
public import TrackReduction
@[expose] public section

open HomotopyTypes HomotopyTypes.Blocks Layers VertexCost Real Filter Topology
namespace SingleSlot.Quantitative
noncomputable section


variable {I : Type} [Fintype I] [Nontrivial I] {d : ℕ}
    (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]
    (j : I) [Nontrivial (G j)]

def multiplier (I : Type) [Fintype I] (d : ℕ) :=
  allowance (Registers.constant (Fintype.card I)) (Fintype.card I) d

set_option maxRecDepth 30000 in
theorem price_bound (hc : OnTracks I) (hd : 2 ≤ d)
    (hj : ∀ i, logSize (G i) ≤ logSize (G j)) :
    (minimum G d:ℝ) ≤ multiplier I d * (alpha d (G j)*d) := by
  let m := Fintype.card I
  obtain ⟨n,hn,hb,hu⟩ := fit (Registers.constant m) (Registers.positive m) m (alpha_ge (G j) d) hd
  rw [alpha_pow (G j) hd] at hb
  have he := fixed_deficit G hc hd hn ((max_budget G j hj).trans hb)
  exact (Nat.cast_le.mpr (Nat.sInf_le (s:={t | overlap G d (diameter G) t}) he.1)).trans hu

theorem order_bounds (hc : OnTracks I) (hd : 2 ≤ d)
    (hj : ∀ i, logSize (G i) ≤ logSize (G j)) :
    0 < (d:ℝ) / (VertexCost.loss d * exp 1) ∧ 0 < multiplier I d * d ∧
    ((d:ℝ) / (VertexCost.loss d * exp 1)) * x d (G j) ≤ minimum G d ∧
    (minimum G d:ℝ) ≤ (multiplier I d * d) * x d (G j) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq : 0 < multiplier I d := by
    unfold multiplier allowance
    exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one (factor_ge _ _ hd)) (by positivity)
  have hx := (phi_bounds (alpha_ge (G j) d)).1
  rw [alpha_spec] at hx
  refine ⟨by unfold VertexCost.loss; positivity,by positivity,fixed_lower G j hd,
    (price_bound G j hc hd hj).trans ?_⟩
  rw [mul_comm (alpha _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem uniform (hc : OnTracks I) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : I → Type) [∀ i, AddCommGroup (H i)]
      [∀ i, Finite (H i)] (t : I) [Nontrivial (H t)],
      (∀ i, logSize (H i) ≤ logSize (H t)) →
      |(minimum H d:ℝ)/(alpha d (H t)*d)-1| < ε := by
  have hm : Tendsto (multiplier I) atTop (𝓝 1) := allowance_limit _ _
  filter_upwards [eventually_ge_atTop 2,
      loss_limit.eventually (lt_mem_nhds (show 1-ε < 1 by linarith)),
      hm.eventually (gt_mem_nhds (show 1 < 1+ε by linarith))]
    with d hd hl hu
  intro H _ _ t _ hj
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h₁ := lower H t hd
  have ha := alpha_ge (H t) d
  have h₂ := (div_le_iff₀ (by positivity : 0 < alpha d (H t)*d)).mpr (price_bound H t hc hd hj)
  change 1-ε < (VertexCost.loss d)⁻¹ at hl
  change multiplier I d < 1+ε at hu
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

#print axioms price_bound
#print axioms order_bounds
#print axioms uniform
end
end SingleSlot.Quantitative
