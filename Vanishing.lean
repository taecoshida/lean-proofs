module
public import Permission
@[expose] public section


/-! A measurable path event with vanishing mean away from the pins. -/
open MeasureTheory Filter Topology
open scoped Classical
namespace PinnedSource
noncomputable section
variable {d : ℕ}

theorem measurable_walk (s y : Site d) (k : ℕ) :
    Measurable (fun η => walk η s k y) := by
  have hoe (z : Site d) : Measurable (fun η : Config d => η z = true) :=
    measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_pi_apply z) measurable_const)
  induction k generalizing y with
  | zero =>
    simp only [walk]
    exact measurable_const.and (hoe _)
  | succ k ih =>
    simp only [walk]
    exact (Measurable.exists (fun z => (ih z).and measurable_const)).and (hoe _)


theorem measurable_finite (s : Site d) : MeasurableSet {η | (cluster η s).Finite} := by
  rw [measurableSet_setOfPred]
  have he : (fun η : Config d => (cluster η s).Finite) =
      fun η => ∃ t : Finset (Site d), ∀ y, (∃ k, walk η s k y) → y ∈ t := by
    funext η
    apply propext
    constructor
    · intro h
      exact ⟨h.toFinset,fun y hy => h.mem_toFinset.mpr hy⟩
    · rintro ⟨t,ht⟩
      exact t.finite_toSet.subset (fun y h => ht y h)
  rw [he]
  refine Measurable.exists (fun t => Measurable.forall (fun y => ?_))
  simp only [imp_iff_not_or]
  exact (Measurable.exists (fun k => measurable_walk s y k)).not.or measurable_const

theorem measurable_closed (S : Finset (Site d)) (x : Site d) : Measurable (closedAt S x) := by
  apply Measurable.of_eval
  intro y
  by_cases he : y = x
  · simp only [closedAt,he,Function.update_self]; exact measurable_const
  simp only [closedAt,Function.update_of_ne he,pin]
  by_cases hy : y ∈ S
  · simp only [ite_eq_left hy]; exact measurable_const
  · simp only [ite_eq_right hy]; exact measurable_pi_apply _

theorem measurable_allowed (S : Finset (Site d)) (x : Site d) :
    MeasurableSet {η | allowed S x η} := by
  rw [measurableSet_setOfPred]
  unfold allowed cluster
  refine Measurable.exists (fun s => measurable_const.and (Measurable.exists (fun y => ?_)))
  exact (Measurable.exists (fun k => (measurable_walk s y k).comp
    (measurable_closed S x))).and measurable_const

def permission (S : Finset (Site d)) (x : Site d) (η : Config d) : ℝ :=
  if allowed S x η then 1 else 0

theorem mean_tends_zero (S : Finset (Site d)) (p : unitInterval) (ht : theta d p = 0) :
    Tendsto (fun x => ∫ η, permission S x η ∂law d p) cofinite (𝓝 0) := by
  have : (cofinite : Filter (Site d)).IsCountablyGenerated := by
    apply HasCountableBasis.isCountablyGenerated (p:=fun s : Set (Site d) => s.Finite) (s:=compl)
    refine ⟨hasBasis_cofinite,?_⟩
    apply (Set.countable_range (fun s : Finset (Site d) => (s : Set (Site d)))).mono
    intro s (hs : s.Finite)
    exact ⟨hs.toFinset,hs.coe_toFinset⟩
  have hm x : Measurable (permission S x) :=
    measurable_const.ite (measurable_allowed S x) measurable_const
  have he : (0:ℝ) = ∫ _η, (0:ℝ) ∂law d p := by simp
  rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall (fun x => (hm x).aestronglyMeasurable)
  · exact Eventually.of_forall (fun x => ae_of_all _ (fun η => by
      unfold permission; split <;> simp))
  · exact integrable_const _
  · filter_upwards [permissions_ae S p ht] with η hh
    exact tendsto_const_nhds.congr' (hh.mono (fun _ h => (ite_eq_right h).symm))
end
end PinnedSource
#print axioms PinnedSource.measurable_finite
#print axioms PinnedSource.measurable_allowed
#print axioms PinnedSource.mean_tends_zero
