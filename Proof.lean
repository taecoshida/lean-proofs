module
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.ModEq
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic
public import PinnedGap

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
namespace PinTest
noncomputable section
variable {d : ℕ}
abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Config (d : ℕ) := Site d → Bool
def law (d : ℕ) (p : unitInterval) : Measure (Config d) :=
  Measure.infinitePi (fun _ : Site d => bernoulliMeasure true false p)
def nbr (x : Site d) : Set (Site d) :=
  Set.range (fun z : Fin d × Bool => x + Pi.single z.1 (if z.2 then 1 else -1))
def walk (η : Config d) (x : Site d) : ℕ → Site d → Prop
  | 0, y => x = y ∧ η y = true
  | k+1, y => (∃ z, walk η x k z ∧ y ∈ nbr z) ∧ η y = true

def cluster (η : Config d) (x : Site d) := {y | ∃ k, walk η x k y}
def theta (d : ℕ) (p : unitInterval) := (law d p).real {η | (cluster η 0).Infinite}
def pin (S : Finset (Site d)) (η : Config d) : Config d :=
  fun x => if x ∈ S then true else η x
def closedAt (S : Finset (Site d)) (x : Site d) (η : Config d) :=
  Function.update (pin S η) x false
def allowed (S : Finset (Site d)) (x : Site d) (η : Config d) :=
  ∃ s, s ∈ S ∧ ∃ y, y ∈ cluster (closedAt S x η) s ∧ x ∈ nbr y
def permission (S : Finset (Site d)) (x : Site d) (η : Config d) : ℝ :=
  if allowed S x η then 1 else 0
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
def critical (d : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ q : unitInterval, x = (q:ℝ) ∧ 0 < theta d q}
end
end PinTest
open PinTest

theorem PinTest.infiniteGap (d : ℕ) (p : unitInterval) (hd : 2 ≤ d) (hp : 0 < p.val) (hu : p.val < 1) :
    (critical d < p.val → ∃ a : ℝ, 0 < a ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p) ∧
    (theta d p = 0 → ∀ S : Finset (Site d), S.Nonempty → gap S p = 0) := by
  have h := Shore.pinned_gap d p hd hp hu
  refine ⟨fun hc => ?_, h.2⟩
  obtain ⟨a, ha, _, hb⟩ := h.1 hc
  exact ⟨a, ha, hb⟩
#print axioms PinTest.infiniteGap
