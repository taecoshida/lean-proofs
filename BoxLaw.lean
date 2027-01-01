module
public import FiniteBox
public import ZeroGap
@[expose] public section

/-! Compare finite Bernoulli sums with the infinite-volume law by
restricting to any injectively indexed set of coordinates. -/
open Finset PinnedSource Ordered ProbabilityTheory MeasureTheory
namespace BoxTransfer
noncomputable section
variable {n d : ℕ} (p : unitInterval) (e : Fin n ↪ Site d)

def sample (η : Config d) : Fin n → Bool := fun i => η (e i)
theorem meas_sample : Measurable (sample e) :=
  Measurable.of_eval (fun i => measurable_pi_apply (e i))

theorem distribution :
    (law d p).map (sample e) = Measure.pi (fun _ : Fin n => bernoulliMeasure true false p) := by
  let R := Set.range e
  let a : R ≃ Fin n := (Equiv.ofInjective e e.injective).symm
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Bool) a
  have he : sample e = g ∘ R.domRestrict := by
    funext x i
    obtain ⟨j,rfl⟩ := a.surjective i
    simp only [Function.comp_apply,g,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    exact congrArg (fun z : R => x z.val) (a.symm_apply_apply j)
  have hm : Measurable (R.domRestrict : Config d → (R → Bool)) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.val)
  rw [he,← Measure.map_map g.measurable hm,law,Measure.infinitePi_map_restrict',
    ← Measure.infinitePi_eq_pi]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : Fin n => bernoulliMeasure true false p) a

theorem weight (x : Fin n → Bool) :
    (Measure.pi (fun _ : Fin n => bernoulliMeasure true false p)).real {x} =
      mass (iid n p) point (x,()) := by
  rw [Measure.real,Measure.pi_singleton,ENNReal.toReal_prod]
  simp only [mass,point,one_mul]
  apply prod_congr rfl
  intro i _
  change (bernoulliMeasure true false p).real {x i} = (bern p).w (x i)
  cases x i
  · exact bernoulliMeasure_real_apply_singleton_right p (by decide)
  · exact bernoulliMeasure_real_apply_singleton_left p (by decide)

theorem integrable (g : (Fin n → Bool) → ℝ) : Integrable (fun η => g (sample e η)) (law d p) :=
  Integrable.comp_measurable (g:=g) Integrable.of_finite (meas_sample e)

theorem average (g : (Fin n → Bool) → ℝ) :
    (∫ η, g (sample e η) ∂law d p) = E (iid n p) point (fun x => g x.1) := by
  rw [← integral_map (meas_sample e).aemeasurable (measurable_of_countable g).aestronglyMeasurable,
    distribution,integral_fintype Integrable.of_finite,E_apply,Fintype.sum_prod_type]
  simp [weight,smul_eq_mul]
end
end BoxTransfer
#print axioms BoxTransfer.distribution
#print axioms BoxTransfer.average
