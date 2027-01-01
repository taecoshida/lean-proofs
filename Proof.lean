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
open PinnedSource Links

theorem PinTest.infiniteGap (d : ℕ) (p : unitInterval) (hd : 2 ≤ d) (hp : 0 < p.val) (hu : p.val < 1) :
    (critical d < p.val → ∃ a : ℝ, 0 < a ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p) ∧
    (theta d p = 0 → ∀ S : Finset (Site d), S.Nonempty → gap S p = 0) := by
  have h := Shore.pinned_gap d p hd hp hu
  refine ⟨fun hc => ?_, h.2⟩
  obtain ⟨a, ha, _, hb⟩ := h.1 hc
  exact ⟨a, ha, hb⟩
#print axioms PinTest.infiniteGap
