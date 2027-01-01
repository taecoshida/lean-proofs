module
public import Reseed
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

open ProbabilityTheory Filter Topology
def seen (T : World d) (η : Config d) := T.filter fun z => η z = true
@[simp] theorem visible : x ∈ seen T η ↔ x ∈ T ∧ η x = true := mem_filter

variable (p)
theorem coin (x : Site d) (b : Bool) :
    (law d p).real {η | η x = b} = if b then p.val else 1-p.val := by
  have h : (law d p).map (fun ω => ω x) = bernoulliMeasure true false p :=
    Measure.infinitePi_map_eval (fun _ : Site d => bernoulliMeasure true false p) x
  cases b
  · have hs := bernoulliMeasure_real_apply_singleton_right (x:=true) (y:=false) p (by decide)
    rw [← h,Measure.real,Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)] at hs
    exact hs
  have hs := bernoulliMeasure_real_apply_singleton_left (x:=true) (y:=false) p (by decide)
  rw [← h,Measure.real,Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)] at hs
  exact hs

def cylinder (T : World d) (P : World d → Prop) := {η | P (seen T η)}
theorem cyl (T : World d) (P : World d → Prop) :
    cylinder T P = (fun η : Config d => fun i : T => η i) ⁻¹' localSet T (fun η => P (seen T η)) := by
  apply project
  intro η ξ h
  rw [show seen T η = seen T ξ from filter_congr fun z hz => by rw [h z hz]]

theorem extra (h : x ∉ T) (b : Bool) (P : World d → Prop) :
    (law d p).real ({η | η x = b} ∩ cylinder T P) =
      (if b then p.val else 1-p.val) * (law d p).real (cylinder T P) := by
  have hi : iIndepFun (fun i (η : Config d) => η i) (law d p) :=
    iIndepFun_infinitePi (P:=fun _ : Site d => bernoulliMeasure true false p)
      (X:=fun _ z => z) (fun _ => measurable_id)
  have H := hi.indepFun_finset {x} T (disjoint_singleton_left.mpr h) (fun i => measurable_pi_apply i)
  have e : {η : Config d | η x = b} =
      (fun η : Config d => fun i : (↑({x} : World d) : Type) => η i) ⁻¹'
      {ω | ω ⟨x,by simp⟩ = b} := rfl
  rw [← coin p x b,e,cyl]
  simp only [Measure.real]
  rw [H.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
        (Set.toFinite _).measurableSet,ENNReal.toReal_mul]

theorem window (T : World d) (P : World d → Prop) :
    (law d p).real (cylinder T P) = pr T p P := by
  induction T using Finset.induction_on generalizing P with
  | empty =>
    by_cases h : P ∅ <;> simp [cylinder,seen,h,pr,mark]
  | @insert x T h ih =>
    let R := fun A => P (insert x A)
    have e : cylinder (insert x T) P =
        ({η | η x = false} ∩ cylinder T P) ∪ ({η | η x = true} ∩ cylinder T R) := by
      ext η
      cases h' : η x <;> simp [cylinder,seen,filter_insert,h',R]
    have hd : Disjoint ({η | η x = false} ∩ cylinder T P) ({η | η x = true} ∩ cylinder T R) :=
      Set.disjoint_left.mpr fun η ha hb => Bool.false_ne_true (Eq.trans ha.1.symm hb.1)
    have hm : MeasurableSet ({η | η x = true} ∩ cylinder T R) := by
      rw [cyl]
      exact (measurableSet_eq_fun (measurable_pi_apply x) measurable_const).inter
        ((Set.toFinite _).measurableSet.preimage (Measurable.of_eval fun _ => measurable_pi_apply _))
    rw [e,measureReal_union hd hm,extra p h,extra p h,ih,ih]
    exact (step p _ h).symm

def barren (x : Site d) (r : ℕ) (η : Config d) :=
  ∀ z, inside z x r → ¬(cluster η z).Infinite

theorem plenty (h : 0 < theta d p) {e : ℝ} (he : 0 < e) :
    ∃ r, ∀ x : Site d, (law d p).real {η | barren x r η} ≤ e := by
  let A := fun r : ℕ => {η : Config d | barren 0 r η}
  have hm : ∀ r, MeasurableSet (A r) := fun r => measurableSet_setOfPred.mpr
    (Measurable.forall fun x => Measurable.forall fun _ => (measurable_inf x).not)
  have ha : Antitone A := fun _ _ h _ hη x hx => hη x fun i => (hx i).trans h
  have hz : (law d p).real (⋂ r, A r) = 0 := by
    refine measureReal_mono_null ?_ (extinction_zero p h)
    intro η hη x
    exact not_not.mp (Set.mem_iInter.mp hη (dist1 (x-0)) x (one_norm x 0))
  obtain ⟨r,hr⟩ := ((falling p A hm ha hz).eventually (gt_mem_nhds he)).exists
  refine ⟨r,fun x => le_trans (Seeds.same p (fun x => barren x r) ?_ x).le hr.le⟩
  intro y η ξ a hh hy z hz hi
  have hg (v : Site d) : η (v + -a) = ξ v := by simpa using (hh (v + -a)).symm
  exact hy (z + -a) (by simpa using move_in (-a) hz)
    (infinite_large.mpr fun m => move_large (-a) hg (infinite_large.mp hi m))

end
end Shore
#print axioms Shore.window
#print axioms Shore.plenty
