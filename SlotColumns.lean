module
public import ColumnFaces
@[expose] public section

/-! Permanent and optional columns, using the explicit interlacing
matrices. A transversal always uses precisely the ambient rank. -/
open Triangular Finset Matrix
namespace SingleSlot
noncomputable section
variable {I : Type} {k l : ℕ}
abbrev Lattice (k l : ℕ) := Fin k → K l → ℤ
abbrev Labels (k l : ℕ) (I : Type) := (Fin k × Fin l) ⊕ (Fin k × I)
def always (k l : ℕ) (I : Type) : Set (Labels k l I) := Set.range Sum.inl
def select (s : Fin k → I) (j : Fin k) := (j,s j)
def picks (s : Fin k → I) : Set (Fin k × I) := Set.range (select s)
def total (l : ℕ) (S : Set (Fin k × I)) : Set (Labels k l I) := always k l I ∪ Sum.inr '' S

theorem card_total [Finite I] (S : Set (Fin k × I)) :
    (total l S).ncard = k*l + S.ncard := by
  have hi : Function.Injective (Sum.inl : Fin k × Fin l → Labels k l I) := Sum.inl_injective
  have hj : Function.Injective (Sum.inr : Fin k × I → Labels k l I) := Sum.inr_injective
  have hd : Disjoint (always k l I) (Sum.inr '' S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,rfl⟩ ⟨q,_,he⟩; contradiction
  rw [total,Set.ncard_union_eq hd,always,Set.ncard_range_of_injective hi,
    Set.ncard_image_of_injective _ hj,Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]

theorem card_picks (s : Fin k → I) : (picks s).ncard = k := by
  have hi : Function.Injective (select s) := fun _ _ h => congrArg Prod.fst h
  rw [picks,Set.ncard_range_of_injective hi,Nat.card_eq_fintype_card,Fintype.card_fin]

def atom {r : ℕ} (j : Fin k) (t : Fin r) : Fin k → Fin r → ℤ :=
  Pi.single j (Pi.single t 1)

theorem range_basis {X : Type} [AddCommGroup X] {r : ℕ}
    (f : (Fin k → Fin r → ℤ) →ₗ[ℤ] X) :
    Submodule.span ℤ (Set.range (fun p : Fin k × Fin r => f (atom p.1 p.2))) = f.range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩; exact LinearMap.mem_range_self _ _
  rintro _ ⟨x,rfl⟩
  have he : x = ∑ j, ∑ t, x j t • atom j t := by
    ext u v
    simp [atom,Pi.single_apply,ite_apply]
  rw [he,map_sum]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  rw [map_sum]
  refine Submodule.sum_mem _ (fun t _ => ?_)
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j,t),rfl⟩)

variable (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ)
abbrev commonMap := common (r:=fun _ => l) b
abbrev chosenMap (s : Fin k → I) := chosen (r:=fun _ => l) b a s

def columns : Labels k l I → Lattice k l
  | .inl (j,t) => commonMap b (atom j t)
  | .inr (j,i) => chosenMap b a (fun _ => i) (atom j (Fin.last l))

theorem fixed_col (s : Fin k → I) (j : Fin k) (t : Fin l) :
    chosenMap b a s (atom j t.castSucc) = columns b a (.inl (j,t)) := by
  funext u
  change (relation (a (s u) u) (b u)).mulVecLin (atom j t.castSucc u) =
    (base (b u)).mulVecLin (atom j t u)
  by_cases he : u = j
  · subst u
    ext i
    simp [atom,Matrix.mulVec,dotProduct,Pi.single_apply]
    rfl
  · simp [atom,he]

theorem special_col (s : Fin k → I) (j : Fin k) :
    chosenMap b a s (atom j (Fin.last l)) = columns b a (.inr (j,s j)) := by
  funext u
  change (relation (a (s u) u) (b u)).mulVecLin (atom j (Fin.last l) u) =
    (relation (a (s j) u) (b u)).mulVecLin (atom j (Fin.last l) u)
  by_cases he : u = j
  · rw [he]
  · simp [atom,he]

theorem common_span :
    subgroup (columns b a) (total l ∅) = (commonMap b).range := by
  rw [subgroup,total,Set.image_empty,Set.union_empty,always,← Set.range_comp,← range_basis]
  rfl

theorem chosen_span (s : Fin k → I) :
    subgroup (columns b a) (total l (picks s)) = (chosenMap b a s).range := by
  rw [subgroup,← range_basis]
  congr 1
  ext x
  constructor
  · rintro ⟨p,(⟨⟨j,t⟩,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩),rfl⟩
    · exact ⟨(j,t.castSucc),fixed_col b a s j t⟩
    exact ⟨(j,Fin.last l),special_col b a s j⟩
  · rintro ⟨⟨j,t⟩,rfl⟩
    cases t using Fin.lastCases with
    | last => exact ⟨_,Or.inr ⟨_,⟨j,rfl⟩,rfl⟩,(special_col b a s j).symm⟩
    | cast t => exact ⟨_,Or.inl ⟨(j,t),rfl⟩,(fixed_col b a s j t).symm⟩
end
end SingleSlot
#print axioms SingleSlot.common_span
#print axioms SingleSlot.chosen_span
