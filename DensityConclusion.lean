module
public import OrdinaryEstimate
@[expose] public section

open Finset Ordered PinnedSource BoxTransfer
open scoped Classical
namespace Density
noncomputable section
variable {d n r : ℕ} {p q u : unitInterval}
open Renormalization Links MeasureTheory Filter Topology


/-- One countable source of the remaining estimates would suffice. -/
def rational_input (d : ℕ) : Prop :=
  ∀ q : unitInterval, (∃ t : ℚ, (t:ℝ) = q) → critical d < (q:ℝ) → (q:ℝ) < 1 → estimate d q

theorem interval_from_rational (h : rational_input d)
    (hp : critical d < (p:ℝ)) (hpu : (p:ℝ) < u) (hu : (u:ℝ) < 1) :
    in_interval d p u := by
  obtain ⟨a,ha,hb⟩ := exists_rat_btwn hpu
  let q : unitInterval := ⟨a,p.2.1.trans ha.le,hb.le.trans u.2.2⟩
  have he := h q ⟨a,rfl⟩ (hp.trans ha) (hb.trans hu)
  intro N
  obtain ⟨r,hr,hr'⟩ := estimate_merges he N
  exact ⟨r,hr,q,ha.le,hb.le,hr'⟩

theorem paper_from_estimate (hd : 2 ≤ d) (hc : critical d < (p:ℝ)) (hp : (p:ℝ) < 1)
    (h : estimate d p) : positiveGap d p :=
  gap_of_merge p hd ((crit_bounds hd).1.trans_lt hc) hp (supercritical p hd hc)
    (estimate_merges h)

theorem paper_from_rational (hd : 2 ≤ d) (h : rational_input d) (p : unitInterval)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    (critical d < (p:ℝ) → ∃ a : ℝ, 0 < a ∧ (∀ r, 1 ≤ r → onBox d r p a) ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p) ∧
    (theta d p = 0 → ∀ S : Finset (Site d), S.Nonempty → gap S p = 0) := by
  refine ⟨fun hc => ?_,fun ht S _ => zero_gap (by omega) S p hp hp' ht⟩
  obtain ⟨x,hx,hx'⟩ := exists_between hc
  let q : unitInterval := ⟨x,(crit_bounds hd).1.trans hx.le,hx'.le.trans p.2.2⟩
  exact gap_interval (p:=q) hd hx hp' (interval_from_rational h hx hx' hp')

/-- A common constant for every higher density and every pin set. -/
theorem uniform_above (hd : 1 ≤ d) (hp : 0 < (p:ℝ)) (h : positiveGap d p) :
    ∃ a : ℝ, 0 < a ∧ ∀ u : unitInterval, (p:ℝ) ≤ u → (u:ℝ) < 1 →
      (∀ r, 1 ≤ r → onBox d r u a) ∧ ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S u := by
  obtain ⟨a,ha,hb,_⟩ := h
  exact ⟨a,ha,fun _ hpu hu => lift_uniform hd ha.le hp hpu hu hb⟩

theorem from_sequence (hd : 2 ≤ d) (ps : ℕ → unitInterval)
    (hlim : Tendsto (fun k => (ps k : ℝ)) atTop (𝓝 (critical d)))
    (ht : ∀ k, critical d < (ps k:ℝ)) (hm : ∀ k, merges d (ps k))
    (hu : critical d < (u:ℝ)) (hu' : (u:ℝ) < 1) : positiveGap d u := by
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hu)).exists
  have hp := (crit_bounds hd).1.trans_lt (ht k)
  exact positive_lift (by omega) hp (le_of_lt hk) hu'
    (gap_of_merge _ hd hp (lt_trans hk hu') (supercritical _ hd (ht k)) (hm k))

end
end Density
#print axioms Density.paper_from_estimate
#print axioms Density.paper_from_rational
#print axioms Density.uniform_above
#print axioms Density.from_sequence
