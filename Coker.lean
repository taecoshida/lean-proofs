module
public import Torsion
@[expose] public section


/-! The top boundary map between the actual chain subgroups and its
cokernel. No completion of the lower skeleton is assumed. -/
open Finset
namespace HomotopyTypes
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {T : Set (Finset V)}

def topBoundary (hT : IsComplex T) (d : ℕ) : chains T (d+1) →ₗ[ℤ] chains T d :=
  boundary.restrict (by
    intro u hu G hg
    rw [boundary_apply] at hg
    obtain ⟨v,hv,hv'⟩ := exists_ne_zero_of_sum_ne_zero hg
    obtain ⟨ht,hc⟩ := hu (insert v G) (right_ne_zero_of_mul hv')
    rw [card_insert_of_notMem (mem_compl.mp hv)] at hc
    exact ⟨hT _ ht _ (subset_insert _ _), Nat.succ.inj hc⟩)

abbrev BoundaryCoker (hT : IsComplex T) (d : ℕ) := ↥(chains T d) ⧸ (topBoundary hT d).range

def forgetCycles (hT : IsComplex T) (d : ℕ) : Homology T d →ₗ[ℤ] BoundaryCoker hT d :=
  Submodule.mapQ _ _ (Submodule.inclusion (show cycles T d ≤ chains T d from inf_le_left))
    (by
      intro z hz
      obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hz
      exact ⟨⟨u,hu⟩,Subtype.ext he⟩)

theorem forget_injective (hT : IsComplex T) (d : ℕ) :
    Function.Injective (forgetCycles hT d) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro m
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [forgetCycles,Submodule.mapQ_apply,Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero]
  rintro ⟨u,hu⟩
  exact ⟨u.val,u.property,congrArg Subtype.val hu⟩

def torMap {A B : Type} [AddCommGroup A] [AddCommGroup B] (j : A →ₗ[ℤ] B) :
    Submodule.torsion ℤ A →ₗ[ℤ] Submodule.torsion ℤ B :=
  j.restrict (by
    intro x hx
    obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp hx
    refine (Submodule.mem_torsion_iff _).mpr ⟨a,?_⟩
    change a.val • j x = 0
    rw [← map_smul]; exact (congrArg j ha).trans (map_zero j))

theorem torsion_coker (hT : IsComplex T) (d : ℕ) :
    Nonempty (Torsion T d ≃ₗ[ℤ] Submodule.torsion ℤ (BoundaryCoker hT d)) := by
  let j := forgetCycles hT d
  have hj := forget_injective hT d
  refine ⟨LinearEquiv.ofBijective (torMap j) ⟨fun x y h => Subtype.ext (hj (congrArg Subtype.val h)),?_⟩⟩
  intro x
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective _ x.val
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp x.property
  have hzero : (Submodule.Quotient.mk (a.val • z) : BoundaryCoker hT d) = 0 := by
    rw [Submodule.Quotient.mk_smul,hz]; exact ha
  obtain ⟨u,hu⟩ := Submodule.Quotient.mk_eq_zero _ |>.mp hzero
  have h : boundary u.val = a.val • z.val := congrArg Subtype.val hu
  have hc : boundary z.val = 0 := by
    have hz' := boundary_boundary u.val
    rw [h,map_smul] at hz'
    exact (smul_eq_zero.mp hz').resolve_left (nonZeroDivisors.ne_zero a.property)
  let y : Homology T d := Submodule.Quotient.mk (⟨z.val,z.property,hc⟩ : cycles T d)
  have hy : j y = x.val := hz
  have ht : y ∈ Submodule.torsion ℤ (Homology T d) := by
    refine (Submodule.mem_torsion_iff _).mpr ⟨a,?_⟩
    change a.val • y = 0
    apply hj
    change j (a.val • y) = j 0
    rw [map_smul,hy,map_zero]; exact ha
  exact ⟨⟨y,ht⟩,Subtype.ext hy⟩

end
end HomotopyTypes
#print axioms HomotopyTypes.torsion_coker
