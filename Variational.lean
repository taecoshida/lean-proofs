module
public import Vanishing
@[expose] public section


/-! Variational definition on the infinite lattice. The pinned product
law is represented by drawing ordinary sites and overwriting the pins. -/
open MeasureTheory Filter ProbabilityTheory
open scoped Classical
namespace PinnedSource
noncomputable section
variable {d : ℕ}
def Cylinder (f : Config d → ℝ) : Prop :=
  ∃ U : Finset (Site d), ∀ η ξ, (∀ y ∈ U, η y = ξ y) → f η = f ξ

def mean (S : Finset (Site d)) (p : unitInterval) (f : Config d → ℝ) :=
  ∫ η, f (pin S η) ∂law d p
def variance (S : Finset (Site d)) (p : unitInterval) (f : Config d → ℝ) :=
  ∫ η, (f (pin S η) - mean S p f)^2 ∂law d p
def localVar (S : Finset (Site d)) (p : unitInterval) (f : Config d → ℝ)
    (x : Site d) (η : Config d) :=
  (p:ℝ) * (1 - p) * (f (Function.update (pin S η) x true) -
    f (Function.update (pin S η) x false))^2
def term (S : Finset (Site d)) (p : unitInterval) (f : Config d → ℝ) (x : Site d) :=
  if x ∈ S then (0:ℝ) else ∫ η, permission S x η * localVar S p f x η ∂law d p
def energy (S : Finset (Site d)) (p : unitInterval) (f : Config d → ℝ) :=
  ∑' x, term S p f x
def quotients (S : Finset (Site d)) (p : unitInterval) : Set ℝ :=
  {r | ∃ f : Config d → ℝ, Cylinder f ∧ 0 < variance S p f ∧ energy S p f / variance S p f = r}
def gap (S : Finset (Site d)) (p : unitInterval) := sInf (quotients S p)

theorem finite_energy (S : Finset (Site d)) (p : unitInterval)
    {f : Config d → ℝ} (hf : Cylinder f) :
    ∃ U : Finset (Site d), energy S p f = ∑ x ∈ U, term S p f x := by
  obtain ⟨U,hU⟩ := hf
  refine ⟨U,tsum_eq_sum (fun x hx => ?_)⟩
  have he (η : Config d) : localVar S p f x η = 0 := by
    have h : f (Function.update (pin S η) x true) = f (Function.update (pin S η) x false) := by
      apply hU
      intro y hy
      have hn : y ≠ x := by rintro rfl; exact hx hy
      rw [Function.update_of_ne hn,Function.update_of_ne hn]
    simp [localVar,h]
  simp [term,he]

theorem energy_nonneg (S : Finset (Site d)) (p : unitInterval) (f : Config d → ℝ) :
    0 ≤ energy S p f := by
  apply tsum_nonneg
  intro x
  unfold term
  split
  · exact le_rfl
  apply integral_nonneg
  intro η
  exact mul_nonneg (by unfold permission; split <;> norm_num)
    (mul_nonneg (mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)) (sq_nonneg _))

theorem quotients_bdd (S : Finset (Site d)) (p : unitInterval) : BddBelow (quotients S p) := by
  refine ⟨0,?_⟩
  rintro _ ⟨f,_,h,rfl⟩
  exact div_nonneg (energy_nonneg S p f) h.le

def readBit (b : Bool) : ℝ := if b then 1 else 0
def test (x : Site d) (η : Config d) : ℝ := readBit (η x)

theorem single_site (p : unitInterval) (x : Site d) (g : Bool → ℝ) :
    (∫ η, g (η x) ∂law d p) = (p:ℝ) * g true + (1-p) * g false := by
  have hm : Measurable g := measurable_of_countable g
  rw [← integral_map (measurable_pi_apply x).aemeasurable hm.aestronglyMeasurable,
    law,Measure.infinitePi_map_eval,integral_bernoulliMeasure]
  rfl

theorem test_var (S : Finset (Site d)) (p : unitInterval) (x : Site d) (hx : x ∉ S) :
    variance S p (test x) = (p:ℝ)*(1-p) := by
  have hm : mean S p (test x) = p := by
    simp only [mean,test,pin,ite_eq_right hx]
    rw [single_site]
    simp [readBit]
  simp only [variance,hm,test,pin,ite_eq_right hx]
  rw [single_site p x (fun b => (readBit b - (p:ℝ))^2)]
  simp [readBit]
  ring
end
end PinnedSource
#print axioms PinnedSource.finite_energy
#print axioms PinnedSource.energy_nonneg
#print axioms PinnedSource.test_var
