module
public import OriginTest
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}

open ProbabilityTheory BoxTransfer
variable (p : unitInterval)

/-- Only finitely many sites, no infinite lattice measure in this definition. -/
def testProbability (d r : ℕ) (p : unitInterval) : ℝ :=
  let S := box (0 : Site d) (16*r)
  (Measure.pi (fun _ : S => bernoulliMeasure true false p)).real
    (localSet S (fun η => ¬acceptable 0 r η))

theorem test_law (d r : ℕ) : testProbability d r p = (law d p).real (origin d r) := by
  let S := box (0 : Site d) (16*r)
  have hp : origin d r = (S.restrict (π:=fun _ => Bool)) ⁻¹'
      localSet S (fun η => ¬acceptable 0 r η) :=
    project _ _ fun η ξ e => not_congr (local_acceptable fun z hz => e z (box_mem.mpr hz))
  have hmap : (law d p).map (S.restrict (π:=fun _ => Bool)) =
      Measure.pi (fun _ : S => bernoulliMeasure true false p) :=
    Measure.infinitePi_map_restrict _
  unfold testProbability
  dsimp only
  rw [hp,Measure.real,Measure.real,← hmap,Measure.map_apply S.measurable_restrict
    (Set.toFinite _).measurableSet]

def passes (d : ℕ) (p : unitInterval) :=
  ∃ r : ℕ, 2 ≤ r ∧ fee d (16*r) * testProbability d r p ≤ 1

theorem test_trigger (hr : 2 ≤ r) (h : fee d (16*r) * testProbability d r p ≤ 1) :
    trigger p (ordinaryBlock d hr) := by
  intro x
  change fee d (16*r) * (law d p).real {η | ¬acceptable x r η} ≤ 1
  rwa [stationary,← test_law]

theorem single_box (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (h : passes d p) :
    0 < theta d p ∧ ∃ a : ℝ, 0 < a ∧ (∀ r, 1 ≤ r → onBox d r p a) ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p := by
  obtain ⟨r,hr,he⟩ := h
  have ht : 1 ≤ 16*r := by omega
  exact ⟨percolates p _ hd ht hp hp' (test_trigger p hr he),
    finite_scale_gap p _ hd ht hp hp' (test_trigger p hr he)⟩

theorem S1_passes (h : S1 d p) : passes d p := by
  let C : ℝ := 2 * cost d * 16^(2*d+4)
  have hC : 0 < C := by have := cost_pos d; unfold C; positivity
  obtain ⟨R,hR⟩ := h (2*d+4) C hC
  let s := R+2
  have hs : 2 ≤ s := by unfold s; omega
  refine ⟨s,hs,?_⟩
  have h₁ := (hR s (by unfold s;omega) 0).1
  have h₂ := (hR (4*s) (by unfold s;omega) 0).2
  have eq : C * (s:ℝ)^(2*d+4) = 2 * fee d (16*s) := by
    unfold C fee
    push_cast
    rw [mul_pow]
    ring
  have hb : C * (s:ℝ)^(2*d+4) * apart p (0 : Site d) (4*s) ≤ 1 := by
    refine le_trans ?_ h₂
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    gcongr
    omega
  rw [eq] at h₁ hb
  have he : origin d s ⊆ {η | absent (0 : Site d) s η} ∪ {η | separated 0 (4*s) η} := by
    intro η
    simp only [origin,acceptable,Set.mem_ofPred_eq,Set.mem_union]
    tauto
  rw [test_law]
  have hu : (law d p).real (origin d s) ≤ miss p (0 : Site d) s + apart p (0 : Site d) (4*s) :=
    (measureReal_mono he (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  refine (mul_le_mul_of_nonneg_left hu (fee_pos d (by omega)).le).trans ?_
  linarith only [h₁,hb]

theorem pinned_single_box (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (h : critical d < (p:ℝ) → passes d p) :
    (critical d < (p:ℝ) → ∃ a : ℝ, 0 < a ∧ (∀ r, 1 ≤ r → onBox d r p a) ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p) ∧
    (theta d p = 0 → ∀ S : Finset (Site d), S.Nonempty → gap S p = 0) :=
  ⟨fun ht => (single_box p hd hp hp' (h ht)).2,
    fun ht S _ => zero_gap (by omega) S p hp hp' ht⟩

#print axioms test_law
#print axioms single_box
#print axioms S1_passes
#print axioms pinned_single_box
end
end Renormalization
