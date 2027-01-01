module

public import Invariance

@[expose] public section

/-!
Hexagon 2612.07427v3, Theorem 1.1. The count is the existing quotient by
continuous homotopy equivalence of the barycentric realizations. The
comparison with arbitrarily fine ordered tuple chains is proved in Compare.
-/
open Filter Topology Asymptotics
namespace VertexCounting
noncomputable section

theorem order_invariant : OrderInvariant := by
  intro n hn X Y e
  exact homology_card (by omega) e (n / 2 + 1)

theorem theorem_T :
    (∀ n, 27 ≤ n → (capacity n : ℝ) ≤ bits (h n)) ∧
    (3 / 2^15 ≤ liminf normalized atTop ∧
      liminf normalized atTop ≤ limsup normalized atTop ∧
      limsup normalized atTop ≤ 1) ∧
    ((fun n => bits (h n)) =Θ[atTop] central) ∧
    (residual h =O[atTop] (fun _ => (1:ℝ))) :=
  ⟨fun _ hn => finite_lower order_invariant hn, bounds order_invariant dedekind_limit,
    logarithmic_order order_invariant dedekind_limit, double_log order_invariant dedekind_limit⟩

end
end VertexCounting
#print VertexCounting.theorem_T
#print axioms VertexCounting.order_invariant
#print axioms VertexCounting.theorem_T
