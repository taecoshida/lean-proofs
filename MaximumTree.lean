module
public import Reduction
@[expose] public section


/-! The maximum torsion order is attained by a rational tree. -/
open Finset HomotopyTypes VertexCost
namespace Kalai
noncomputable section

def maximumOrder (d n : ℕ) : ℕ :=
  sSup (Set.range (fun T : Set (Finset (Fin n)) => Nat.card (Torsion T d)))

variable {n d : ℕ}
theorem le_maximum (T : Set (Finset (Fin n))) (d : ℕ) :
    Nat.card (Torsion T d) ≤ maximumOrder d n :=
  le_csSup (Set.finite_range _).bddAbove ⟨T,rfl⟩

theorem maximum_minor [NeZero n] (d : ℕ) :
    ∃ c : Row (Fin n) d → Col (Fin n) d,
      (minor c).det ≠ 0 ∧ (minor c).det.natAbs = maximumOrder d n := by
  let f := fun T : Set (Finset (Fin n)) => Nat.card (Torsion T d)
  obtain ⟨T,hT⟩ := Nat.sSup_mem (s:=Set.range f) (Set.range_nonempty f) (Set.finite_range _).bddAbove
  obtain ⟨c,hc,hh⟩ := dominates T d
  refine ⟨c,hc,le_antisymm ?_ (hT.symm.trans_le hh)⟩
  rw [← torsion_order c hc]
  exact le_maximum _ _

theorem maximum_tree (hd : 1 ≤ d) (hn : d+1 ≤ n) :
    ∃ T : Set (Finset (Fin n)), onVertices d T ∧ (∀ F, F.card ≤ d → F ∈ T) ∧
      RationalAcyclic T ∧ Nat.card (Torsion T d) = maximumOrder d n ∧
      Nat.card (Homology T d) = maximumOrder d n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨c,hc,hh⟩ := maximum_minor (n:=n) d
  have hp : 0 < Fintype.card (Row (Fin n) d) := by
    rw [row_count,Fintype.card_fin]; exact Nat.choose_pos (by omega)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hp
  exact ⟨faces c,⟨complex c,fun v => Or.inl (by simpa using hd),fun _ hg => size_bound c hg,
    simplex c i, Or.inr ⟨i,rfl⟩, top_size c i⟩,fun _ hh => Or.inl hh,tree_acyclic c hc,
    (torsion_order c hc).trans hh,(order c hc).trans hh⟩

theorem max_positive [NeZero n] (d : ℕ) : 0 < maximumOrder d n := by
  obtain ⟨c,hc,hh⟩ := maximum_minor (n:=n) d
  exact (Int.natAbs_pos.mpr hc).trans_eq hh
end
end Kalai
#print axioms Kalai.maximum_minor
#print axioms Kalai.maximum_tree
