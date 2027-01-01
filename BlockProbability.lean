module
public import BlockTower
public import Mathlib.Probability.Independence.InfinitePi
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}

open ProbabilityTheory

def box (x : Site d) (t : ℕ) : Finset (Site d) :=
  univ.image (fun a : Fin d → Fin (2*t+1) => (fun i => x i + ((a i).val:ℤ) - t : Site d))

theorem box_mem : z ∈ box x t ↔ inside z x t := by
  rw [box,mem_image]
  constructor
  · rintro ⟨a,_,rfl⟩ i
    have := (a i).isLt
    dsimp only
    omega
  intro h
  refine ⟨fun i => ⟨(z i - x i + t).toNat,by have := h i; omega⟩,mem_univ _,?_⟩
  funext i
  dsimp only
  have := h i
  omega

theorem box_size (x : Site d) (t : ℕ) : #(box x t) ≤ (2*t+1)^d := by
  unfold box
  exact card_image_le.trans_eq (by simp)

def localSet (S : Finset (Site d)) (P : Config d → Prop) : Set (S → Bool) :=
  {ω | P (fun z => if h : z ∈ S then ω ⟨z,h⟩ else false)}

theorem project (S : Finset (Site d)) (P : Config d → Prop)
    (h : ∀ η ξ, (∀ z ∈ S, η z = ξ z) → (P η ↔ P ξ)) :
    {η | P η} = (fun η : Config d => fun i : S => η i) ⁻¹' localSet S P := by
  ext η
  exact h _ _ fun z hz => by simp [hz]

theorem observable (P : Config d → Prop)
    (h : ∀ η ξ, (∀ z, inside z x t → η z = ξ z) → (P η ↔ P ξ)) : Measurable P := by
  apply measurableSet_setOfPred.mp
  rw [project (box x t) P (fun η ξ e => h η ξ fun z hz => e z (box_mem.mpr hz))]
  exact ((Set.toFinite _).measurableSet).preimage (Measurable.of_eval fun _ =>
    measurable_pi_apply _)

variable (p : unitInterval)

def fail (B : Block d t) (x : Site d) := {η | ¬B.good x η}

theorem disjoint_failure (B : Block d t) (h : ¬inside x y (2*t)) :
    (law d p).real (fail B x ∩ fail B y) =
    (law d p).real (fail B x) * (law d p).real (fail B y) := by
  have hp (z : Site d) : fail B z =
      (fun η : Config d => fun i : box z t => η i) ⁻¹'
        localSet (box z t) (fun η => ¬B.good z η) :=
    project _ _ fun η ξ e => not_congr
      (B.localGood z η ξ fun v hv => e v (box_mem.mpr hv))
  have hxy : Disjoint (box x t) (box y t) :=
    disjoint_left.mpr fun z hx hy => h (concat (Links.flip (box_mem.mp hx)) (box_mem.mp hy)
      (by omega))
  have hi : iIndepFun (fun i (η : Config d) => η i) (law d p) :=
    iIndepFun_infinitePi (P:=fun _ : Site d => bernoulliMeasure true false p)
      (X:=fun _ z => z) (fun _ => measurable_id)
  have H := hi.indepFun_finset _ _ hxy (fun i => measurable_pi_apply i)
  simp only [hp,Measure.real]
  rw [H.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
        (Set.toFinite _).measurableSet,ENNReal.toReal_mul]

theorem failure_union {ι : Type} (S : Finset ι) (f : ι → Set (Config d)) (E : Set (Config d))
    {z : ℝ} (cover : ∀ η ∈ E, ∃ i ∈ S, η ∈ f i)
    (each : ∀ i ∈ S, (law d p).real (f i) ≤ z) :
    (law d p).real E ≤ (#S:ℝ) * z := by
  have h : E ⊆ ⋃ i ∈ S, f i := by
    intro η hη
    obtain ⟨i,hi,he⟩ := cover η hη
    exact Set.mem_iUnion₂.mpr ⟨i,hi,he⟩
  exact (measureReal_mono h (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le S f).trans
    ((sum_le_sum each).trans_eq (by simp)))

theorem initial_failure (x : Site d) :
    (law d p).real (fail (initial d) x) ≤ (3:ℝ)^d * (1-(p:ℝ)) := by
  have hp (i : Site d) : (law d p).real {η | η i = false} = 1-(p:ℝ) := by
    have h : (law d p).map (fun ω => ω i) = bernoulliMeasure true false p :=
      Measure.infinitePi_map_eval (fun _ : Site d => bernoulliMeasure true false p) i
    have hs := bernoulliMeasure_real_apply_singleton_right (x:=true) (y:=false) p (by decide)
    rw [← h,Measure.real,Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)] at hs
    exact hs
  refine (failure_union p (box x 1) (fun i => {η | η i = false}) _ ?_
    (fun i _ => (hp i).le)).trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr p.2.2))
  · intro η e
    change ¬∀ z, inside z x 1 → η z = true at e
    push Not at e
    obtain ⟨z,hz,he⟩ := e
    exact ⟨z,box_mem.mpr hz,by simpa using he⟩
  exact_mod_cast box_size x 1

#print axioms disjoint_failure
#print axioms initial_failure
end
end Renormalization
