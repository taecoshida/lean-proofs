module
public import Sparse
@[expose] public section

/-! Retain a maximal rationally independent family of columns. -/
open Finset Module Submodule RankGap
open scoped Classical
namespace Pivot
variable {I J : Type} [Fintype I] [Fintype J]

theorem compare_ranks (A : Matrix I J ℤ) (K : Type) [Field K] {s : ℕ} (hs : 7 ≤ s)
    (ha : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1)
    (hl : ∀ j, (univ.filter (fun i => A i j ≠ 0)).card ≤ s)
    (ho : ∀ j k, j ≠ k → ∀ i l, A i j ≠ 0 → A i k ≠ 0 →
      A l j ≠ 0 → A l k ≠ 0 → i = l) :
    alpha s * (A.map (Int.cast : ℤ → ℚ)).rank ≤ ((A.map (Int.cast : ℤ → K)).rank:ℝ) := by
  let Q := A.map (Int.cast : ℤ → ℚ)
  obtain ⟨L,c,hc,hspan,hi⟩ := exists_linearIndependent' ℚ Q.col
  let : Fintype L := Fintype.ofInjective c hc
  have hcard : Q.rank = Fintype.card L := by
    rw [← Matrix.finrank_span_range_col,← hspan,finrank_span_eq_card hi]
  have hh := sparse_rank (A.submatrix id c) K hs hi
    (fun i j => ha i (c j)) (fun j => hl (c j))
    (fun j k h => ho (c j) (c k) (hc.ne h))
  rw [hcard]
  exact hh.trans (Nat.cast_le.mpr ((A.map (Int.cast : ℤ → K)).rank_submatrix_le id c))
end Pivot
#print axioms Pivot.compare_ranks
