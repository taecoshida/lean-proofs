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

/-- Finite open covers with path connected, integrally acyclic nonempty intersections.
The comparison is required only in positive degree. This general theorem is not assumed
by any of the unconditional bounds or the open-star construction. -/
def NerveComparison : Prop :=
  ∀ (n k : ℕ), 0 < k → ∀ (Y : Type) [TopologicalSpace Y] (U : Fin n → Set Y),
    (∀ i, IsOpen (U i)) → (∀ y, ∃ i, y ∈ U i) →
    (∀ s : Finset (Fin n), s.Nonempty → (meetSets U s).Nonempty → Acyclic (meetSets U s)) →
    Nat.card (SimplicialRealization.ReducedHomology (coverNerve U) (k+1)) =
      Nat.card ((integralHomology k).obj (TopCat.of Y))

theorem comparison_of_nerve (hN : NerveComparison) : Comparison := by
  intro n hn X
  have eq := hN n (n/2) (by omega) (points X) (stars X) (star_open X) (stars_cover X)
    (fun s => acyclic_stars X)
  rw [nerve_eq (by omega)] at eq
  exact eq

end
end VertexCounting
#print axioms VertexCounting.acyclic_stars
#print axioms VertexCounting.comparison_of_nerve
