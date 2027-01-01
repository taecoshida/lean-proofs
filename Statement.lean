module

public import HomologyComparison

@[expose] public section

/-!
The four conclusions of Theorem 1.1 as printed in 2612.07427v3.
Use subtraction in the reals and write the logarithms and binomial
coefficients explicitly. Both proof paths are checked against this type.
-/
namespace VertexCounting
open Filter Topology Asymptotics
noncomputable section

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

theorem capacity_real {n : ℕ} (hn : 27 ≤ n) :
    (capacity n : ℝ) =
      ((n - 14).choose (n / 2 - 1) : ℝ) + ((n - 15).choose (n / 2 - 2) : ℝ) - 2 := by
  unfold capacity
  rw [Nat.cast_sub (two_le_sum hn),Nat.cast_add,Nat.cast_ofNat]

theorem paper_via_singular : PaperStatement := by
  refine ⟨?_,theorem_T_via_singular.2⟩
  intro n hn
  rw [← capacity_real hn]
  exact theorem_T_via_singular.1 n hn

theorem paper_via_vietoris : PaperStatement := by
  refine ⟨?_,theorem_T.2⟩
  intro n hn
  rw [← capacity_real hn]
  exact theorem_T.1 n hn

end
end VertexCounting
#print VertexCounting.PaperStatement
#print axioms VertexCounting.paper_via_singular
#print axioms VertexCounting.paper_via_vietoris
