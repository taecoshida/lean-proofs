module
public import ScaleFree
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory BoxTransfer
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}
open ProbabilityTheory Filter Topology

theorem infinite_large : (cluster η x).Infinite ↔ ∀ r, large η x r := by
  constructor
  · intro h r
    obtain ⟨y,hy⟩ := h.nonempty
    have hx : x ∈ cluster η x := ⟨0,rfl,first_open hy⟩
    by_contra hg
    apply h
    apply (box x r).finite_toSet.subset
    intro z hz
    have hl : dist1 (z-x) < r := lt_of_not_ge fun he => hg ⟨z,hz,x,hx,he⟩
    exact box_mem.mpr fun i => (one_norm z x i).trans hl.le
  intro h hf
  obtain ⟨m,hm⟩ := ((hf.prod hf).image (fun a => dist1 (a.1-a.2))).bddAbove
  obtain ⟨u,hu,v,hv,he⟩ := h (m+1)
  exact (Nat.not_succ_le_self m) (he.trans (hm ⟨(u,v),⟨hu,hv⟩,rfl⟩))

theorem measurable_inf (x : Site d) :
    Measurable (fun ω => (cluster ω x).Infinite) := by
  simp only [infinite_large]
  exact Measurable.forall (measurable_large x)

def dry (η : Config d) : Prop := ∀ x, (cluster η x).Finite

theorem dry_meas : Measurable (@dry d) :=
  Measurable.forall (fun x => by simpa only [Set.Infinite,not_not] using (measurable_inf x).not)

theorem dry_change (S : Finset (Site d)) (h : ∀ z, ξ z = true → z ∈ S ∨ η z = true)
    (hh : dry η) : dry ξ := by
  intro x
  let T := insert x S
  have hs := shell_finite T.finite_toSet
  apply (T.finite_toSet.union (hs.biUnion (fun z _ => hh z))).subset
  rintro y ⟨k,hw⟩
  have hin (z : Site d) (hz : ξ z = true) : z ∈ T ∨ η z = true :=
    (h z hz).imp_left (fun h' => mem_insert_of_mem h')
  rcases walk_cover T (mem_insert_self _ _) hin hw with hy|⟨z,hz,hz'⟩
  · exact Or.inl hy
  exact Or.inr (Set.mem_biUnion hz hz')

theorem dry_outside (S : Finset (Site d)) (h : ∀ z, z ∉ S → η z = ξ z) : dry η ↔ dry ξ := by
  constructor
  · exact dry_change S fun z hz => or_iff_not_imp_left.mpr fun hm => (h z hm).trans hz
  exact dry_change S fun z hz => or_iff_not_imp_left.mpr fun hm => (h z hm).symm.trans hz

theorem falling (p : unitInterval) (E : ℕ → Set (Config d)) (he : ∀ r, MeasurableSet (E r))
    (hm : Antitone E) (hz : (law d p).real (⋂ r, E r) = 0) :
    Tendsto (fun r => (law d p).real (E r)) atTop (𝓝 0) := by
  have ht := tendsto_measure_iInter_atTop (μ:=law d p) (fun r => (he r).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [← hz]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

end
end Renormalization
#print axioms Renormalization.dry_outside
