module
public import Selection
@[expose] public section


/-! Induction on rectangular column sets. Project away the columns
hit by selected rows. Their span is contained in the projection kernel. -/
open Finset Module Submodule RankGap
open scoped Classical
namespace Pivot
noncomputable section
variable {I J K : Type} [Field K] [Fintype I] [Fintype J]

theorem block_rank (v : I → J → K) (U : Finset I) (D : Finset J)
    (hd : ∀ j ∈ D, j ∉ cols v U) :
    rk v U + rk (fun i (j : ↥D) => v i j.val) univ ≤ rk v univ := by
  let p : (J → K) →ₗ[K] (↥D → K) :=
    { toFun := fun x j => x j.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L := space v univ
  have hl : space v U ≤ L := space_mono v (subset_univ _)
  have hker : space v U ≤ ((p.domRestrict L).ker).map L.subtype := by
    intro x hx
    refine ⟨⟨x,hl hx⟩,?_,rfl⟩
    change p x = 0
    ext j
    apply vanishing v (R:=U) (k:=j.val) _ hx
    intro i hi
    by_contra he
    exact hd j.val j.property ((mem_cols _).mpr ⟨i,(mem_inc _).mpr ⟨hi,he⟩⟩)
  have hle := finrank_mono hker
  rw [finrank_map_subtype_eq] at hle
  have h := (p.domRestrict L).finrank_range_add_finrank_ker
  have he : (p.domRestrict L).range = space (fun i (j : ↥D) => v i j.val) univ := by
    rw [LinearMap.range_domRestrict]
    unfold L space
    rw [map_span,Set.image_image]; rfl
  rw [he] at h
  unfold rk
  exact_mod_cast (show finrank K (space v U) +
      finrank K (space (fun i (j : ↥D) => v i j.val) univ) ≤ finrank K L by omega)

def active (v : I → J → K) := univ.filter (fun i => 0 < (supp v i).card)

theorem active_card (v : I → J → K) (q : I → J → ℚ)
    (he : ∀ i j, q i j ≠ 0 ↔ v i j ≠ 0)
    (hi : LinearIndependent ℚ (fun j i => q i j)) :
    cols v (active v) = univ ∧ Fintype.card J ≤ (active v).card := by
  constructor
  · refine eq_univ_of_forall (fun j => (mem_cols v).mpr ?_)
    obtain ⟨i,hne⟩ := Function.ne_iff.mp (hi.ne_zero j)
    have hn := (he i j).mp hne
    exact ⟨i,(mem_inc v).mpr ⟨mem_filter.mpr ⟨mem_univ _,
      card_pos.mpr ⟨j,(mem_supp _).mpr hn⟩⟩,hn⟩⟩
  · let M := Matrix.of q
    have hspan : span ℚ (Set.range M.row) ≤ space q (active v) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases h : i ∈ active v
      · exact subset_span (Set.mem_image_of_mem q h)
      have hz : M.row i = 0 := by
        ext j
        by_contra hn
        exact h (mem_filter.mpr ⟨mem_univ _,card_pos.mpr
          ⟨j,(mem_supp _).mpr ((he i j).mp hn)⟩⟩)
      rw [hz]; exact zero_mem _
    have hr : M.rank = Fintype.card J :=
      finrank_span_eq_card (b:=M.col) hi
    rw [← hr,← Matrix.finrank_span_range_row]
    refine (finrank_mono hspan).trans ?_
    unfold space
    rw [← coe_image]
    exact (finrank_span_finset_le_card _).trans card_image_le

end
end Pivot
#print axioms Pivot.block_rank
#print axioms Pivot.active_card
