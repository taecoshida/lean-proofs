module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import CommonFamily

@[expose] public section

theorem DeckTest.common {J : Type} [Fintype J] (G : J → Type) [∀ j, AddCommGroup (G j)] [∀ j, Finite (G j)] :
    ∃ N, ∀ n ≥ N, OB.Realizes n G := OB.Rim.Joint.finite_family G
#print axioms DeckTest.common
