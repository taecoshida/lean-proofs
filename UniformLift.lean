module
public import EnergyLift
@[expose] public section

open Finset Ordered PinnedSource BoxTransfer
open scoped Classical
namespace Density
noncomputable section
variable {d n r : ℕ} {p q u : unitInterval}

open Renormalization Links
theorem box_lift {a : ℝ} (ha : 0 ≤ a) (hp : 0 < (p:ℝ)) (hpu : (p:ℝ) ≤ u)
    (hu : (u:ℝ) < 1) (h : onBox d r p a) : onBox d r u a := by
  obtain ⟨q,hq⟩ := sprinkle hpu hu
  obtain ⟨e,he,h⟩ := h
  refine ⟨e,he,fun f => ?_⟩
  have hm := monotone q (fun y => h (forced f y))
  rw [scale] at hm
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = a*((p:ℝ)*box_variance u f) := by ring
    _ ≤ a*((u:ℝ)*spread p q f) := mul_le_mul_of_nonneg_left (spread_le hq f) ha
    _ = (u:ℝ)*(a*spread p q f) := by ring
    _ ≤ (u:ℝ)*mu q (fun y => box_energy p e (forced f y)) :=
      mul_le_mul_of_nonneg_left hm u.2.1
    _ ≤ _ := energy_lift e hq f

theorem lift_uniform (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a)
    (hp : 0 < (p:ℝ)) (hpu : (p:ℝ) ≤ u) (hu : (u:ℝ) < 1)
    (h : ∀ r, 1 ≤ r → onBox d r p a) :
    (∀ r, 1 ≤ r → onBox d r u a) ∧ ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S u := by
  have hb := fun r hr => box_lift ha hp hpu hu (h r hr)
  exact ⟨hb,fun _ hs => gap_bound u hd (hp.trans_le hpu) hu
    (fun R => ⟨R+1,by omega,hb _ (by omega)⟩) hs⟩

theorem positive_lift (hd : 1 ≤ d) (hp : 0 < (p:ℝ)) (hpu : (p:ℝ) ≤ u)
    (hu : (u:ℝ) < 1) (h : positiveGap d p) : positiveGap d u := by
  obtain ⟨a,ha,h,_⟩ := h
  exact ⟨a,ha,lift_uniform hd ha.le hp hpu hu h⟩

theorem zero_subcritical (hd : 1 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (hs : (p:ℝ) < critical d) :
    ∀ S : Finset (Site d), gap S p = 0 := by
  have ht : theta d p = 0 := by
    refine le_antisymm (le_of_not_gt fun h => hs.not_ge ?_) MeasureTheory.measureReal_nonneg
    have hb : BddBelow (occupied d) := by
      refine ⟨0,?_⟩
      rintro _ ⟨q,rfl,_⟩; exact q.2.1
    exact csInf_le hb (show (p:ℝ) ∈ occupied d from ⟨p,rfl,h⟩)
  exact fun S => zero_gap hd S p hp hp' ht

end
end Density
#print axioms Density.box_lift
#print axioms Density.lift_uniform
#print axioms Density.positive_lift
#print axioms Density.zero_subcritical
