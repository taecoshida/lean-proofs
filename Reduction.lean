module
public import Completion
@[expose] public section


/-! Domination by a tree, retaining the original vertex set. -/
open Finset HomotopyTypes Matrix Module TorsionBound VertexCost
namespace Kalai
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V]

theorem reduction (T : Set (Finset V)) (d : ℕ) :
    ∃ c : Row V d → Col V d, (minor c).det ≠ 0 ∧
      Nonempty (Torsion T d ↪ Homology (faces c) d) := by
  classical
  obtain ⟨c,b,hd,hv,hz⟩ := completion T d
  obtain ⟨e⟩ := present c
  choose f hf using fun x : Torsion T d => Submodule.Quotient.mk_surjective _ x.val
  let g := fun x => (presentation c).mkQ (proj d (f x).val)
  refine ⟨c,hd,⟨⟨e.symm ∘ g,e.symm.injective.comp ?_⟩⟩⟩
  intro x y he
  have hh : proj d (f x).val - proj d (f y).val ∈ presentation c :=
    (Submodule.Quotient.mk_eq_zero _).mp
      ((map_sub (presentation c).mkQ _ _).trans (sub_eq_zero.mpr he))
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp (x-y).property
  have ha' : (Submodule.Quotient.mk (a.val • (f x - f y)) : Homology T d) = 0 := by
    rw [Submodule.Quotient.mk_smul,Submodule.Quotient.mk_sub,hf,hf]
    exact ha
  have h := (projected_zero _).mp ha'
  simp only [Submodule.coe_smul_of_tower,Submodule.coe_sub,map_smul,map_sub] at h
  have h' := detect (columns T d) b _ hv hz hh (nonZeroDivisors.ne_zero a.property) h
  have hm := (projected_zero (f x - f y)).mpr (by simpa using h')
  rw [Submodule.Quotient.mk_sub,hf,hf,sub_eq_zero] at hm
  exact Subtype.ext hm

theorem torsion_order (c : Row V d → Col V d) (h : (minor c).det ≠ 0) :
    Nat.card (Torsion (faces c) d) = (minor c).det.natAbs := by
  have : Finite (Homology (faces c) d) :=
    (Nat.card_pos_iff.mp ((order c h).symm ▸ Int.natAbs_pos.mpr h)).2
  rw [← order c h]
  apply Nat.card_congr
  refine Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,?_⟩
  intro z
  refine ⟨⟨z,(Submodule.mem_torsion_iff _).mpr ?_⟩,rfl⟩
  refine ⟨⟨(addOrderOf z : ℤ),mem_nonZeroDivisors_of_ne_zero (by
    exact_mod_cast (addOrderOf_pos z).ne')⟩,?_⟩
  change (addOrderOf z : ℤ) • z = 0
  rw [natCast_zsmul,addOrderOf_nsmul_eq_zero]

theorem dominates (T : Set (Finset V)) (d : ℕ) :
    ∃ c : Row V d → Col V d, (minor c).det ≠ 0 ∧
      Nat.card (Torsion T d) ≤ (minor c).det.natAbs := by
  obtain ⟨c,h,⟨u⟩⟩ := reduction T d
  have : Finite (Homology (faces c) d) :=
    (Nat.card_pos_iff.mp ((order c h).symm ▸ Int.natAbs_pos.mpr h)).2
  exact ⟨c,h, (Nat.card_le_card_of_injective u u.injective).trans_eq (order c h)⟩
end
end Kalai
#print axioms Kalai.reduction
#print axioms Kalai.torsion_order
#print axioms Kalai.dominates
