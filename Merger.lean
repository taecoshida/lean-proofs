module
public import Supercritical
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory BoxTransfer
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}
open ProbabilityTheory Filter Topology

variable (p : unitInterval)

/-- One failure probability, one center, no decay rate. -/
def merges (d : ℕ) (p : unitInterval) : Prop :=
  ∀ R : ℕ, ∃ r ≥ R, 2 * toll d * apart p (0 : Site d) (4*r) ≤ 1

theorem S1_merges (h : S1 d p) : merges d p := by
  obtain ⟨R,hR⟩ := h 0 (2*toll d) (by have := toll_pos d; positivity)
  intro r
  refine ⟨R+r,by omega,?_⟩
  simpa only [pow_zero,mul_one] using (hR (4*(R+r)) (by omega) 0).2

theorem test_bound (d r : ℕ) :
    testProbability d r p ≤ miss p (0 : Site d) r + apart p (0 : Site d) (4*r) := by
  rw [test_law]
  have hu : origin d r ⊆ {η | absent (0 : Site d) r η} ∪ {η | separated 0 (4*r) η} := by
    intro η h
    by_cases ha : absent 0 r η
    · exact Or.inl ha
    exact Or.inr (Classical.byContradiction fun hb => h ⟨ha,hb⟩)
  exact (measureReal_mono hu).trans (measureReal_union_le _ _)

theorem gap_of_merge (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (h : 0 < theta d p) (hm : merges d p) : positiveGap d p := by
  have he := (abundance p h).const_mul (2*toll d)
  rw [mul_zero] at he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  obtain ⟨r,hr,ha⟩ := hm (N+2)
  have hn : 2*toll d * miss p (0 : Site d) r < 1 := hN r (by omega)
  refine (scale_free p hd hp hp' (by omega : 2 ≤ r) ?_).2
  have hu := mul_le_mul_of_nonneg_left (test_bound p d r) (toll_pos d).le
  linarith only [hu,hn,ha]

theorem pinned_merger (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (hm : critical d < (p:ℝ) → merges d p) :
    (critical d < (p:ℝ) → ∃ a : ℝ, 0 < a ∧ (∀ r, 1 ≤ r → onBox d r p a) ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p) ∧
    (theta d p = 0 → ∀ S : Finset (Site d), S.Nonempty → gap S p = 0) :=
  ⟨fun hc => gap_of_merge p hd hp hp' (supercritical p hd hc) (hm hc),
    fun ht S _ => zero_gap (by omega) S p hp hp' ht⟩

theorem persistent_separation (hd : 2 ≤ d) (hc : critical d < (p:ℝ))
    (hp' : (p:ℝ) < 1) (hn : ¬positiveGap d p) :
    ∀ᶠ r : ℕ in atTop, 1 < 2 * toll d * apart p (0 : Site d) (4*r) := by
  have hf : ¬merges d p := fun h => hn (gap_of_merge p hd ((crit_bounds hd).1.trans_lt hc) hp'
    (supercritical p hd hc) h)
  unfold merges at hf
  push Not at hf
  exact eventually_atTop.mpr hf
end
end Renormalization
#print axioms Renormalization.S1_merges
#print axioms Renormalization.gap_of_merge
#print axioms Renormalization.pinned_merger
#print axioms Renormalization.persistent_separation
