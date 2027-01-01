module
public import HomologyComparison
public import Bridge
@[expose] public section

open VertexCounting Interference
namespace Short
theorem countByOrder {n N j : ℕ} (hn : 0 < n) (hj : 0 < j)
    (a : System) (y : ℕ → ℤ)
    (X : (Fin N → Bool) → OnVertices n)
    (x : (Fin N → Bool) → ℕ → ℤ)
    (run : ∀ w, Run a N y (x w) (fun i => if hi : i < N then w ⟨i,hi⟩ else false))
    (orderEq : ∀ w, Nat.card (SimplicialRealization.ReducedHomology (X w).val (j+1)) =
      (x w N).natAbs) : 2^N ≤ h n := by
  apply count a y X x run
  intro v w eq
  obtain ⟨e⟩ := (Quotient.exact eq : Nonempty (ContinuousMap.HomotopyEquiv
    (points (X v)) (points (X w))))
  obtain ⟨f⟩ := integral_comparison hn (X v) j hj
  obtain ⟨g⟩ := integral_comparison hn (X w) j hj
  rw [← orderEq, ← orderEq]
  exact Nat.card_congr ((f.toEquiv.trans (singularIso e j).toLinearEquiv.toEquiv).trans g.symm.toEquiv)
#print axioms countByOrder
end Short
