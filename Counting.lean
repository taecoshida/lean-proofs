module
public import Solution
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public section


/-!
Counting supplement to Hexagon 2612.07427v3, Theorem 1.1.
The concrete invariant here is the order of the middle reduced homology group.
A separate transfer lemma applies to any classifier preserving this invariant.
-/
open Finset Filter Topology
open SimplicialRealization

namespace VertexCounting

abbrev OnVertices (n : ℕ) :=
  {T : Set (Finset (Fin n)) // IsComplex T ∧ ∀ v, {v} ∈ T}

noncomputable def bits (x : ℕ) : ℝ := Real.log x / Real.log 2
end VertexCounting
