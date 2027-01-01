module
public import PinnedSource
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
@[expose] public section


/-! Ordinary independent site percolation and finite clusters. -/
open MeasureTheory ProbabilityTheory Filter
namespace PinnedSource
noncomputable section
variable {d : ℕ}
abbrev Config (d : ℕ) := Site d → Bool
def law (d : ℕ) (p : unitInterval) : Measure (Config d) :=
  Measure.infinitePi (fun _ : Site d => bernoulliMeasure true false p)
instance (d : ℕ) (p : unitInterval) : IsProbabilityMeasure (law d p) := by
  unfold law; infer_instance

def nbr (x : Site d) : Set (Site d) :=
  Set.range (fun z : Fin d × Bool => x + Pi.single z.1 (if z.2 then 1 else -1))
theorem nbr_finite (x : Site d) : (nbr x).Finite := Set.finite_range _

def walk (η : Config d) (x : Site d) : ℕ → Site d → Prop
  | 0, y => x = y ∧ η y = true
  | k+1, y => (∃ z, walk η x k z ∧ y ∈ nbr z) ∧ η y = true

def cluster (η : Config d) (x : Site d) := {y | ∃ k, walk η x k y}
def theta (d : ℕ) (p : unitInterval) := (law d p).real {η | (cluster η 0).Infinite}

theorem walk_shift (η ξ : Config d) (a : Site d) (h : ∀ x, ξ (x+a) = η x)
    (x y : Site d) (k : ℕ) (hw : walk η x k y) : walk ξ (x+a) k (y+a) := by
  induction k generalizing y with
  | zero =>
    rw [walk] at hw ⊢
    exact ⟨congrArg (· + a) hw.1,(h y).trans hw.2⟩
  | succ k ih =>
    rw [walk] at hw ⊢
    obtain ⟨⟨z,hz,⟨i,rfl⟩⟩,he⟩ := hw
    refine ⟨⟨z+a,ih z hz,⟨i,?_⟩⟩,(h _).trans he⟩
    exact add_right_comm _ _ _

theorem finite_clusters (p : unitInterval) (ht : theta d p = 0) :
    ∀ᵐ η ∂law d p, ∀ x, (cluster η x).Finite := by
  have ht0 : ∀ᵐ η ∂law d p, (cluster η 0).Finite := by
    rw [ae_iff]
    exact (ENNReal.toReal_eq_zero_iff _ |>.mp ht).resolve_right (measure_ne_top _ _)
  rw [ae_all_iff]
  intro x
  let e := Equiv.addRight (-x)
  let u := MeasurableEquiv.piCongrLeft (fun _ : Site d => Bool) e
  have hp : MeasurePreserving u (law d p) (law d p) :=
    ⟨u.measurable,Measure.infinitePi_map_piCongrLeft
       (fun _ : Site d => bernoulliMeasure true false p) e⟩
  filter_upwards [hp.quasiMeasurePreserving.ae ht0] with η hh
  refine Set.Finite.of_injOn (f:=e) ?_ e.injective.injOn hh
  rintro y ⟨k,hk⟩
  have h (z : Site d) : u η (z + -x) = η z := by
    change (MeasurableEquiv.piCongrLeft (fun _ : Site d => Bool) e) η (e z) = _
    rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  have := walk_shift η _ (-x) h x y k hk
  rw [add_neg_cancel] at this
  exact ⟨k,this⟩
end
end PinnedSource
#print axioms PinnedSource.finite_clusters
