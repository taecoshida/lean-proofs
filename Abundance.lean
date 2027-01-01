module
public import InfiniteArms
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory BoxTransfer
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}
open ProbabilityTheory Filter Topology

variable (p : unitInterval)
def rightTail (S : Finset (Site d)) := (↑S : Set (Site d))ᶜ
def restore (S : Finset (Site d)) (ω : ↥(rightTail S) → Bool) : Config d :=
  fun z => if h : z ∈ rightTail S then ω ⟨z,h⟩ else false

theorem restored (S : Finset (Site d)) : Measurable (restore S) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ rightTail S
  · simp only [restore,dite_eq_left hi]
    exact measurable_pi_apply _
  simp only [restore,dite_eq_right hi];exact measurable_const

def extinct (d : ℕ) := {η : Config d | dry η}
def arm (d r : ℕ) := {η : Config d | large η 0 r}

theorem arm_independent (d r : ℕ) :
    (law d p).real (extinct d ∩ arm d r) =
    (law d p).real (extinct d) * (law d p).real (arm d r) := by
  let S := box (0 : Site d) (2*r)
  have hs : extinct d =
      (fun η : Config d => fun i : ↥(rightTail S) => η i) ⁻¹' ((restore S) ⁻¹' extinct d) := by
    ext η
    apply dry_outside S
    intro z hz
    simp only [restore,dite_eq_left (show z ∈ rightTail S from hz)]
  have ht : arm d r = (fun η : Config d => fun i : ↥S => η i) ⁻¹'
      localSet S (fun ω => large ω 0 r) := by
    apply project
    intro η ξ e
    have same : ∀ z, inside z 0 (2*r) → η z = ξ z := fun z h => e z (box_mem.mpr h)
    exact ⟨visible (selfIn _ 0) (by omega) same,visible (selfIn _ 0) (by omega)
      (fun z h => (same z h).symm)⟩
  have hi : iIndepFun (fun i (η : Config d) => η i) (law d p) :=
    iIndepFun_infinitePi (P:=fun _ : Site d => bernoulliMeasure true false p)
      (X:=fun _ z => z) (fun _ => measurable_id)
  have hh := hi.indepFun_set (rightTail S) (↑S : Set (Site d)) disjoint_compl_left
    (fun i => measurable_pi_apply i)
  have hme : MeasurableSet (extinct d) := measurableSet_setOfPred.mpr dry_meas
  have he := hh.measure_inter_preimage_eq_mul _ (localSet S (fun ω => large ω 0 r))
    (hme.preimage (restored S)) (Set.toFinite _).measurableSet
  rw [hs,ht,Measure.real,Measure.real,Measure.real,← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal he

theorem extinction_zero (h : 0 < theta d p) : (law d p).real (extinct d) = 0 := by
  let A := fun r => extinct d ∩ arm d r
  have hm : Antitone A := fun _ _ h _ h' => ⟨h'.1,bigger (fun _ e => e) h'.2 h⟩
  have hz : (⋂ r, A r) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro η hη
    have hall := Set.mem_iInter.mp hη
    exact (infinite_large.mpr (fun r => (hall r).2)) ((hall 0).1 0)
  have ht := falling p A (fun r => (measurableSet_setOfPred.mpr dry_meas).inter
    (measurableSet_setOfPred.mpr (measurable_large 0 r))) hm (by rw [hz,measureReal_empty])
  have hu : (law d p).real (extinct d) * theta d p ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    exact Eventually.of_forall fun r => (mul_le_mul_of_nonneg_left
      (measureReal_mono (show {η : Config d | (cluster η 0).Infinite} ⊆ arm d r from
        fun _ h' => infinite_large.mp h' r)) measureReal_nonneg).trans_eq
        (arm_independent p d r).symm
  exact le_antisymm (le_of_mul_le_mul_right (by simpa using hu :
    (law d p).real (extinct d) * theta d p ≤ 0 * theta d p) h) measureReal_nonneg

end
end Renormalization
#print axioms Renormalization.extinction_zero
