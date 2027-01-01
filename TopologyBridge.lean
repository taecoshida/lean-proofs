module

public import TheoremT
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

@[expose] public section

/-!
Theorem 1.1, Hexagon 2612.07427v3. Use the singular homology functor in Mathlib
with integral coefficients. The remaining topological input is a comparison
of the *specific simplicial chain presentation* with singular homology in
positive degree. Homotopy invariance of the latter is proved below.
-/
open CategoryTheory AlgebraicTopology Asymptotics Filter
namespace VertexCounting
noncomputable section

def integralHomology (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)

theorem singular_map_eq {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g)
    (k : ℕ) : (integralHomology k).map f = (integralHomology k).map g := by
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H (ModuleCat.of ℤ ℤ) k

def singularIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) :
    (integralHomology k).obj (TopCat.of X) ≅ (integralHomology k).obj (TopCat.of Y) where
  hom := (integralHomology k).map (TopCat.ofHom e.toFun)
  inv := (integralHomology k).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp, ← (integralHomology k).map_id (TopCat.of X)]
    obtain ⟨H⟩ := e.left_inv
    apply singular_map_eq
    exact H
  inv_hom_id := by
    rw [← Functor.map_comp, ← (integralHomology k).map_id (TopCat.of Y)]
    obtain ⟨H⟩ := e.right_inv
    apply singular_map_eq
    exact H

def singularOrder {n : ℕ} (X : OnVertices n) : ℕ :=
  Nat.card ((integralHomology (n / 2)).obj (TopCat.of (points X)))

theorem singular_invariant {n : ℕ} {X Y : OnVertices n}
    (e : ContinuousMap.HomotopyEquiv (points X) (points Y)) :
    singularOrder X = singularOrder Y :=
  Nat.card_congr (singularIso e (n / 2)).toLinearEquiv.toEquiv

/-- Only positive middle degrees occur. Equality of cardinalities suffices. -/
def Comparison : Prop :=
  ∀ (n : ℕ), 27 ≤ n → ∀ X : OnVertices n, order X = singularOrder X

theorem invariant_of_comparison (comp : Comparison) : OrderInvariant := by
  intro n hn X Y e
  rw [comp n hn X, comp n hn Y]
  exact singular_invariant e

theorem logarithmic_order_of_comparison (comp : Comparison) (hk : Kleitman) :
    (fun n => bits (h n)) =Θ[atTop] central :=
  logarithmic_order (invariant_of_comparison comp) hk

end
end VertexCounting
#print axioms VertexCounting.singularIso
#print axioms VertexCounting.singular_invariant
#print axioms VertexCounting.logarithmic_order_of_comparison
