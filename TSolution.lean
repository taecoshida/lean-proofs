module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Tactic
public import Statement

@[expose] public section

/-!
Theorem 1.1 of Tae Coshida, Hexagon 2612.07427v5 (not peer reviewed).
h(n) counts geometric-realization homotopy equivalence classes of complexes
on exactly n labelled vertices; all singletons are present. Labels do not
change the class. The proposition contains the finite lower bound, normalized
liminf/limsup bounds, logarithmic order and bounded double-log error.
Definitions below reproduce the corresponding source definitions, in a new namespace.
-/
open Finset Filter Topology Asymptotics
namespace PalomarT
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

def PaperStatement : Prop :=
  let b := fun n : ℕ => (n.choose (n / 2) : ℝ)
  let l := fun n : ℕ => Real.log (h n) / Real.log 2
  (∀ n : ℕ, 27 ≤ n →
      ((n - 14).choose (n / 2 - 1) : ℝ) + ((n - 15).choose (n / 2 - 2) : ℝ) - 2 ≤ l n) ∧
    (3 / 2^15 ≤ liminf (fun n => l n / b n) atTop ∧
      liminf (fun n => l n / b n) atTop ≤ limsup (fun n => l n / b n) atTop ∧
      limsup (fun n => l n / b n) atTop ≤ 1) ∧
    (l =Θ[atTop] b) ∧
    ((fun n => Real.log (l n) / Real.log 2 - ((n:ℝ) - (Real.log n / Real.log 2) / 2))
      =O[atTop] (fun _ => (1:ℝ)))

theorem theorem_1_1 : PaperStatement := by
  exact VertexCounting.paper_via_singular

-- Alternate existing route, same statement; not a separate mathematical claim.
example : PaperStatement := by
  exact VertexCounting.paper_via_vietoris

end
end PalomarT

#print axioms PalomarT.theorem_1_1
