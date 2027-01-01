module
public import Stars
@[expose] public section


/-!
The open-star intersections are acyclic for Mathlib singular homology.
The general homological nerve comparison is an explicit outstanding hypothesis.
-/
namespace VertexCounting
open AlgebraicTopology CategoryTheory
open scoped Topology
noncomputable section

def Acyclic (Y : Type) [TopologicalSpace Y] : Prop :=
  PathConnectedSpace Y ∧ ∀ k : ℕ, k ≠ 0 →
    Subsingleton ((integralHomology k).obj (TopCat.of Y))

theorem acyclic_of_contractible (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] :
    Acyclic Y := by
  refine ⟨inferInstance, fun k hk => ?_⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Y
  have z : Limits.IsZero ((integralHomology k).obj (TopCat.of Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) k
      (ModuleCat.of ℤ ℤ) (TopCat.of Unit) hk
  exact ModuleCat.isZero_iff_subsingleton.mp (z.of_iso (singularIso e k))

theorem acyclic_stars {n : ℕ} (X : OnVertices n) {s : Finset (Fin n)} (hs : s.Nonempty)
    (h : (meetSets (stars X) s).Nonempty) : Acyclic (meetSets (stars X) s) := by
  letI := contract_star hs h
  exact acyclic_of_contractible _


end
end VertexCounting
