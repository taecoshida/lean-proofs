module
public import MinorTree
@[expose] public section

/-! Determinant averaging gives a witness at every admissible size,
without an external enumeration theorem. -/
open Finset Matrix HomotopyTypes VertexCost
namespace Kalai

theorem big_tree {n d : ℕ} (hd : 1 ≤ d) (hn : d+1 ≤ n) :
    ∃ T : Set (Finset (Fin n)), treeAt d (Homology T d) n ∧
      0 < Nat.card (Homology T d) ∧
      ((n-1).choose d).factorial * n ^ ((n-2).choose d) ≤
        (n.choose (d+1)) ^ ((n-1).choose d) * (Nat.card (Homology T d)) ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have hh : d+1 ≤ Fintype.card (Fin n) := by simpa using hn
  have hn' : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have : Nonempty (Col (Fin n) d) := Fintype.card_pos_iff.mp (by
    rw [col_count]; exact Nat.choose_pos hh)
  obtain ⟨c,hc⟩ := large_minor (A (Fin n) d)
  change ((Fintype.card (Row (Fin n) d)).factorial:ℤ) * (M (Fin n) d).det ≤
    _ * (minor c).det ^ 2 at hc
  rw [gram_det _ _ hh hn',row_count,col_count,Fintype.card_fin] at hc
  have hpos : (0:ℤ) < ((n-1).choose d).factorial * (n:ℤ) ^ ((n-2).choose d) := by
    have : 0 < n := by omega
    positivity
  have hne : (minor c).det ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero] at hc
    exact hpos.not_ge hc
  refine ⟨faces c,minor_tree hd hn c hne,?_,?_⟩
  · rw [order c hne]; exact Int.natAbs_pos.mpr hne
  · rw [order c hne]
    have h := hc
    rw [← sq_abs (minor c).det,← Int.natCast_natAbs] at h
    exact_mod_cast h
end Kalai
#print axioms Kalai.big_tree
