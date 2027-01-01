module
public import UniformLift
@[expose] public section

open Finset Ordered PinnedSource BoxTransfer
open scoped Classical
namespace Density
noncomputable section
variable {d n r : ℕ} {p q u : unitInterval}
open Renormalization Links MeasureTheory Filter Topology


theorem miss_antitone (x : Site d) (r : ℕ) (h : (p:ℝ) ≤ q) : miss q x r ≤ miss p x r := by
  have hl := projectLaw (d:=d) p q h p low (lower_law p q h)
  have hh := projectLaw (d:=d) p q h q high (upper_law p q h)
  have hm := measurableSet_setOfPred.mpr (measurable_absent x r)
  unfold miss
  rw [← hl.measureReal_preimage hm.nullMeasurableSet,← hh.measureReal_preimage hm.nullMeasurableSet]
  have hle : ∀ i, low i = true → high i = true := by decide
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω hω ⟨y,hy,he⟩
  exact hω ⟨y,hy,bigger (η:=projectBits low ω) (ξ:=projectBits high ω)
    (fun i => hle (ω i)) he le_rfl⟩

/-- Failure at u forces separation uniformly through any closed
supercritical interval ending at u, at all sufficiently large scales. -/
theorem interval_obstruction (hd : 2 ≤ d) (hp : critical d < (p:ℝ))
    (hu : (u:ℝ) < 1) (hf : ¬ positiveGap d u) :
    ∀ᶠ r : ℕ in atTop, ∀ q : unitInterval, (p:ℝ) ≤ q → (q:ℝ) ≤ u →
      1 < 2 * toll d * apart q (0 : Site d) (4*r) := by
  have he := (abundance p (supercritical p hd hp)).const_mul (2*toll d)
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 2]
    with r h hr q hq hqu
  have hm := mul_le_mul_of_nonneg_left (miss_antitone (0 : Site d) r hq)
    (show 0 ≤ 2*toll d by have := toll_pos d; positivity)
  have hx := mul_le_mul_of_nonneg_left (test_bound q d r) (toll_pos d).le
  have hq' := ((crit_bounds hd).1.trans_lt hp).trans_le hq
  by_contra! ha
  apply hf
  apply positive_lift (by omega) hq' hqu hu
  refine (scale_free q hd hq' (hqu.trans_lt hu) hr ?_).2
  change 2*toll d * miss p (0 : Site d) r < 1 at h
  linarith only [hx,hm,h,ha]

def in_interval (d : ℕ) (p u : unitInterval) :=
  ∀ N : ℕ, ∃ r ≥ N, ∃ q : unitInterval, (p:ℝ) ≤ q ∧ (q:ℝ) ≤ u ∧
    2 * toll d * apart q (0 : Site d) (4*r) ≤ 1

theorem gap_interval (hd : 2 ≤ d) (hp : critical d < (p:ℝ))
    (hu : (u:ℝ) < 1) (h : in_interval d p u) : positiveGap d u := by
  by_contra hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp (interval_obstruction hd hp hu hf)
  obtain ⟨r,hr,q,hp',hq,he⟩ := h N
  exact he.not_gt (hN r hr q hp' hq)

/-- One finite test anywhere below the requested density suffices. -/
theorem gap_one_lower (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hpu : (p:ℝ) ≤ u)
    (hu : (u:ℝ) < 1) (hr : 2 ≤ r) (h : toll d * testProbability d r p ≤ 1) :
    positiveGap d u :=
  positive_lift (by omega) hp hpu hu (scale_free p hd hp (hpu.trans_lt hu) hr h).2

end
end Density
#print axioms Density.interval_obstruction
#print axioms Density.gap_interval
#print axioms Density.gap_one_lower
