module
public import Abundance
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory BoxTransfer
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}
open ProbabilityTheory Filter Topology

variable (p q : unitInterval)

def width (h : (p:ℝ) ≤ q) : NNReal := ⟨(q:ℝ)-p,sub_nonneg.mpr h⟩
def triLaw (h : (p:ℝ) ≤ q) : Measure (Fin 3) :=
  unitInterval.toNNReal p • Measure.dirac 0 + width p q h • Measure.dirac 1 +
    unitInterval.toNNReal (unitInterval.symm q) • Measure.dirac 2

def low (i : Fin 3) : Bool := decide (i = 0)
def high (i : Fin 3) : Bool := decide (i ≠ 2)

theorem lower_law (h : (p:ℝ) ≤ q) :
    (triLaw p q h).map low = bernoulliMeasure true false p := by
  have he : width p q h + unitInterval.toNNReal (unitInterval.symm q) =
      unitInterval.toNNReal (unitInterval.symm p) := by
    apply NNReal.eq
    change (q:ℝ)-p+(1-q) = 1-p
    ring
  have hm : Measurable low := Measurable.of_discrete
  simp only [triLaw,Measure.map_add _ _ hm,Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac,show low 0 = true by rfl,show low 1 = false by rfl,
    show low 2 = false by rfl,add_assoc,← add_smul,he,bernoulliMeasure_def]

theorem upper_law (h : (p:ℝ) ≤ q) :
    (triLaw p q h).map high = bernoulliMeasure true false q := by
  have he : unitInterval.toNNReal p + width p q h = unitInterval.toNNReal q := by
    apply NNReal.eq
    change (p:ℝ) + (q-p) = q
    ring
  have hm : Measurable high := Measurable.of_discrete
  simp only [triLaw,Measure.map_add _ _ hm,Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac,show high 0 = true by rfl,show high 1 = true by rfl,
    show high 2 = false by rfl,← add_smul,he,bernoulliMeasure_def]

instance triProb (h : (p:ℝ) ≤ q) : IsProbabilityMeasure (triLaw p q h) := by
  constructor
  have he := congrArg (fun μ : Measure Bool => μ Set.univ) (lower_law p q h)
  simpa only [Measure.map_apply (show Measurable low from Measurable.of_discrete)
    MeasurableSet.univ,Set.preimage_univ,measure_univ] using he

def projectBits (f : Fin 3 → Bool) (ω : Site d → Fin 3) : Config d := fun i => f (ω i)

theorem projectLaw (h : (p:ℝ) ≤ q) (u : unitInterval) (f : Fin 3 → Bool)
    (hf : (triLaw p q h).map f = bernoulliMeasure true false u) :
    MeasurePreserving (projectBits (d:=d) f)
      (Measure.infinitePi fun _ : Site d => triLaw p q h) (law d u) := by
  have hm : Measurable f := Measurable.of_discrete
  refine ⟨Measurable.of_eval fun i => hm.comp (measurable_pi_apply i),?_⟩
  unfold projectBits law
  rw [Measure.infinitePi_map_pi _ (f:=fun _ => f) (fun _ => hm)]
  simp only [hf]

theorem theta_mono (d : ℕ) (h : (p:ℝ) ≤ q) : theta d p ≤ theta d q := by
  have hl := projectLaw (d:=d) p q h p low (lower_law p q h)
  have hh := projectLaw (d:=d) p q h q high (upper_law p q h)
  have hm : MeasurableSet {η : Config d | (cluster η 0).Infinite} :=
    measurableSet_setOfPred.mpr (measurable_inf 0)
  unfold theta
  rw [← hl.measureReal_preimage hm.nullMeasurableSet,← hh.measureReal_preimage hm.nullMeasurableSet]
  have hle : ∀ i, low i = true → high i = true := by decide
  exact measureReal_mono (fun ω hω => Set.Infinite.mono
    (enlarge (η:=projectBits low ω) (ξ:=projectBits high ω) (fun i => hle (ω i)) 0) hω)
end
end Renormalization
#print axioms Renormalization.theta_mono
