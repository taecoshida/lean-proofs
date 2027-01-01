module
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Order.Antichain
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.UnitInterval
public import Std
public import Build

@[expose] public section
open Finset Filter Topology Asymptotics
namespace ShortCount
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V]


def IsComplex (T : Set (Finset V)) : Prop := ∀ G ∈ T, ∀ G', G' ⊆ G → G' ∈ T

abbrev OnVertices (n : ℕ) :=
  {T : Set (Finset (Fin n)) // IsComplex T ∧ ∀ v, {v} ∈ T}

/-- Barycentric realization with the subspace topology. -/
def points {n : ℕ} (X : OnVertices n) : Set (Fin n → ℝ) :=
  {p | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
    ∃ F ∈ X.val, ∀ v, v ∉ F → p v = 0}

def htRel (n : ℕ) : Setoid (OnVertices n) where
  r X Y := Nonempty (ContinuousMap.HomotopyEquiv (points X) (points Y))
  iseqv := {
    refl := fun X => ⟨ContinuousMap.HomotopyEquiv.refl (points X)⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

def ht {n : ℕ} (X : OnVertices n) := Quotient.mk (htRel n) X

def h (n : ℕ) := (Set.range (ht (n := n))).ncard

end
end ShortCount
open ShortCount

theorem ShortCount.interference :
    (∀ n : ℕ, 46 ≤ n →
       (n.choose (n / 2) : ℝ) / 2^43 ≤ Real.log (h n) / Real.log 2) ∧
    ((fun n => Real.log (h n) / Real.log 2) =Θ[atTop] (fun n => (n.choose (n / 2) : ℝ))) ∧
    ((fun n => Real.log (Real.log (h n) / Real.log 2) / Real.log 2 -
      ((n:ℝ) - (Real.log n / Real.log 2) / 2)) =O[atTop] (fun _ => (1:ℝ)))  := N.neon
#print axioms ShortCount.interference
