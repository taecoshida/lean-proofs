module
public import PowerRoom
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]

open Real Filter Topology HomotopyTypes.Blocks
variable {r u : ℕ}
variable (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G] (q : Bool)

theorem upper (hd : 2 ≤ d) {y : ℝ} (hy : fast d (gamma q d G) < y) :
    ∀ᶠ r : ℕ in atTop, ratio q d G r < y := by
  obtain ⟨u,a,hu,ha,hlt,hy'⟩ := near G q hd hy
  let K := (1:ℝ) + d + overhead q d G u
  have hh := (scale_tends G hd).const_mul_atTop (sub_pos.mpr hy')
  filter_upwards [eventually_ge_atTop 1,enough G q hd hu ha hlt,hh.eventually
    (eventually_gt_atTop K)] with r hr hle hK
  rw [ratio,div_lt_iff₀ (scale_pos G d hr)]
  refine lt_of_le_of_lt (Nat.cast_le.mpr hle) ?_
  rw [Nat.cast_add,board,Nat.cast_add]
  have he := Nat.ceil_lt_add_one (mul_pos (fast_pos d ha) (scale_pos G d hr)).le
  unfold K at hK
  linarith

theorem power_limit (hd : 2 ≤ d) :
    Tendsto (ratio q d G) atTop (𝓝 (fast d (gamma q d G))) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun _ => upper G q hd⟩
  intro y hy
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact hy.trans_le (lower G q hd hr)

/-- The same statement for the ordinary minimum (false) and the rational tree
    minimum (true), with a supremum over all positive integer exponents. -/
theorem packing_limits_b (hd : 2 ≤ d) :
    0 < gamma q d G ∧ gamma q d G ≤ mu d ∧
      Tendsto (fun r : ℕ => (cost q d (Fin r → G) : ℝ) / (r * logSize G)^((d:ℝ)⁻¹))
        atTop (𝓝 (((d.factorial:ℝ)/gamma q d G)^((d:ℝ)⁻¹))) :=
  ⟨(bounds G q hd).1,(bounds G q hd).2,power_limit G q hd⟩

#print axioms packing_limits_b
end
end PowerPack
