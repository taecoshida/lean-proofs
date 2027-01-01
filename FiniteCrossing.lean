module
public import SeedCriterion
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Seeds
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p u : unitInterval}
open ProbabilityTheory

def failure (d s r : ℕ) (p : unitInterval) :=
  let S := box (0 : Site d) (16*r)
  (Measure.pi (fun _ : S => bernoulliMeasure true false p)).real
    (localSet S (fun η => ¬spanAt 0 s r η))

theorem finite_law (d s r : ℕ) (p : unitInterval) : failure d s r p = missing d p s r := by
  let S := box (0 : Site d) (16*r)
  have he : {η : Config d | ¬spanAt 0 s r η} =
      (S.restrict (π:=fun _ => Bool)) ⁻¹' localSet S (fun η => ¬spanAt 0 s r η) :=
    project _ _ fun η ξ e => not_congr (span_local fun z hz => e z (box_mem.mpr hz))
  have hm : (law d p).map (S.restrict (π:=fun _ => Bool)) =
      Measure.pi (fun _ : S => bernoulliMeasure true false p) :=
    Measure.infinitePi_map_restrict _
  unfold missing
  dsimp only [failure]
  rw [he,← hm,Measure.real,Measure.real,Measure.map_apply S.measurable_restrict
    (Set.toFinite _).measurableSet]

/-- The only probability test here is decreasing in p. It concerns
open paths between specified finite sets in a finite cube. -/
def certifies (d : ℕ) (u : unitInterval) :=
  ∃ (p : unitInterval) (s r : ℕ), 0 < (p:ℝ) ∧ (p:ℝ) < u ∧ 1 ≤ r ∧ s ≤ r ∧
    penalty d * ((3:ℝ)^d * loadSize d s) ≤ (r:ℝ)*((u:ℝ)-p)*(p:ℝ)^loadSize d s ∧
    penalty d * failure d s r p ≤ 1

theorem certified (hd : 2 ≤ d) (hu : (u:ℝ) < 1) (he : certifies d u) : positiveGap d u := by
  obtain ⟨p,s,r,hp,hpu,hr,hs,hv,hl⟩ := he
  rw [finite_law] at hl
  exact finite_span hd hp hpu hu hr hs hv hl

/-- A sufficient input for the full supercritical statement. -/
def crossing_input (d : ℕ) :=
  ∀ u : unitInterval, critical d < (u:ℝ) → (u:ℝ) < 1 → certifies d u

theorem sufficient (d : ℕ) (p u : unitInterval) (hp : 0 < (p:ℝ)) (hpu : (p:ℝ) < u)
    (hh : corridors d p) : certifies d u := by
  obtain ⟨s,hs⟩ := hh
  let a := ((u:ℝ)-p)*p.val^loadSize d s
  have ha : 0 < a := mul_pos (sub_pos.mpr hpu) (pow_pos hp _)
  obtain ⟨N,hN⟩ := exists_nat_gt (penalty d * ((3:ℝ)^d * loadSize d s) / a)
  obtain ⟨r,hr,h⟩ := hs (N+s+1)
  refine ⟨p,s,r,hp,hpu,by omega,by omega,?_,by rwa [finite_law]⟩
  rw [mul_assoc (r:ℝ)]
  exact (div_le_iff₀ ha).mp (hN.le.trans (Nat.cast_le.mpr (by omega)))

theorem paper_from_crossings (hd : 2 ≤ d) (h : crossing_input d)
    (u : unitInterval) (hp : 0 < (u:ℝ)) (hu : (u:ℝ) < 1) :
    (critical d < (u:ℝ) → ∃ a : ℝ, 0 < a ∧ (∀ r, 1 ≤ r → onBox d r u a) ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S u) ∧
    (theta d u = 0 → ∀ S : Finset (Site d), S.Nonempty → gap S u = 0) :=
  ⟨fun hc => certified hd hu (h u hc hu),fun ht S _ => zero_gap (by omega) S u hp hu ht⟩

theorem crossing_obstruction (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hpu : (p:ℝ) < u)
    (hu : (u:ℝ) < 1) (hn : ¬positiveGap d u) (s : ℕ) :
    ∃ R, ∀ r ≥ R, 1 < penalty d * failure d s r p := by
  have h : ¬corridors d p := fun hc => hn (gap_of_corridors hd hp hpu hu hc)
  unfold corridors at h
  push Not at h
  simp only [finite_law]
  exact h s


end
end Seeds
#print axioms Seeds.finite_law
#print axioms Seeds.certified
#print axioms Seeds.sufficient
#print axioms Seeds.paper_from_crossings
#print axioms Seeds.crossing_obstruction
