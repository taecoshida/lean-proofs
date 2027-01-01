module
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic
public import PHYSICS_NOGO_C01_LEAN_R2_MAIN

@[expose] public section


open Matrix
open scoped LinearAlgebra.Projectivization

namespace DirectionTest

/-! ## The frozen theorem T1 -/

/-- Rational directions: points of `ℙ²(ℚ)` (Definition 2.1). -/
abbrev Dir := ℙ ℚ (Fin 3 → ℚ)

/-- An integer vector is primitive if only units divide all coordinates. -/
def Primitive (v : Fin 3 → ℤ) : Prop := ∀ d : ℤ, (∀ i, d ∣ v i) → IsUnit d

/-- `S₃(6)`: directions spanned by a primitive integer vector of norm `2^a 3^b`
(Definition 2.2). -/
def S36 : Set Dir :=
  {p | ∃ (v : Fin 3 → ℤ) (hv : (fun i => (v i : ℚ)) ≠ 0), Primitive v ∧
      p = Projectivization.mk ℚ (fun i => (v i : ℚ)) hv ∧ ∃ a b : ℕ, v ⬝ᵥ v = 2 ^ a * 3 ^ b}

/-- T1: there is a map `c : S₃(6) → {0,1}` with sum `1` on every triple of pairwise
orthogonal directions of `S₃(6)` (Definitions 2.3, 2.4, Theorem 2.5).
Only the statement is given here. -/
def T1Statement : Prop :=
  ∃ c : S36 → Fin 2, ∀ u v w : S36,
    Projectivization.orthogonal u.1 v.1 → Projectivization.orthogonal u.1 w.1 →
    Projectivization.orthogonal v.1 w.1 →
    (c u : ℕ) + (c v : ℕ) + (c w : ℕ) = 1

end DirectionTest

theorem DirectionTest.existsColoring : DirectionTest.T1Statement := KSProbe.T1_full
#print axioms DirectionTest.existsColoring
