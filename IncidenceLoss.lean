module
public import SparseGeneral
public import ChainMatrix
public import RankLoss
@[expose] public section


/-! The signed incidence matrix has the exact local hypotheses of
the sparse rank theorem, including in characteristic two. -/
open Finset Module RankGap
open scoped Classical
namespace HomotopyTypes
variable {V : Type} [LinearOrder V] [Fintype V] {T : Set (Finset V)} {d : ℕ}

theorem incident {G : FacesOf T d} {F : FacesOf T (d+1)}
    (h : incidenceMat T d G F ≠ 0) :
    ∃ v ∈ F.val, F.val.erase v = G.val ∧ incidenceMat T d G F = incidence v G.val := by
  change boundary (cell F.val) G.val ≠ 0 at h
  rw [boundary_cell_apply] at h
  obtain ⟨v,hv,hh⟩ := exists_ne_zero_of_sum_ne_zero h
  have he : F.val.erase v = G.val := by by_contra hn; exact hh (ite_eq_right hn)
  refine ⟨v,hv,he,?_⟩
  change boundary (cell F.val) G.val = _
  rw [boundary_cell_apply,sum_eq_single_of_mem v hv (fun u hu hn => ite_eq_right
    (fun he' => hn ((erase_inj F.val hu).mp (he'.trans he.symm)))),ite_eq_left he]

theorem incident_sub {G : FacesOf T d} {F : FacesOf T (d+1)}
    (h : incidenceMat T d G F ≠ 0) : G.val ⊆ F.val := by
  obtain ⟨v,_,e,_⟩ := incident h
  rw [← e]; exact erase_subset _ _

theorem tri_entries (T : Set (Finset V)) (d : ℕ) (G : FacesOf T d) (F : FacesOf T (d+1)) :
    incidenceMat T d G F = -1 ∨ incidenceMat T d G F = 0 ∨ incidenceMat T d G F = 1 := by
  by_cases he : incidenceMat T d G F = 0
  · exact Or.inr (Or.inl he)
  obtain ⟨v,_,_,hv⟩ := incident he
  rw [hv,incidence]
  rcases neg_one_pow_eq_or ℤ (G.val.filter (· < v)).card with hh|hh <;> simp [hh]

theorem column_size (T : Set (Finset V)) (d : ℕ) (F : FacesOf T (d+1)) :
    (univ.filter (fun G => incidenceMat T d G F ≠ 0)).card ≤ d+1 := by
  let S := univ.filter (fun G => incidenceMat T d G F ≠ 0)
  have hs : S.image Subtype.val ⊆ F.val.image F.val.erase := by
    intro q h
    obtain ⟨G,hG,rfl⟩ := mem_image.mp h
    obtain ⟨v,hv,e,_⟩ := incident (mem_filter.mp hG).2
    exact mem_image.mpr ⟨v,hv,e⟩
  refine le_trans ?_ F.property.2.le
  exact (card_image_of_injective S Subtype.val_injective).symm.le.trans
    ((card_le_card hs).trans card_image_le)

theorem overlap_one (T : Set (Finset V)) (d : ℕ) (F F' : FacesOf T (d+1)) (hF : F ≠ F')
    (G H : FacesOf T d) (a : incidenceMat T d G F ≠ 0) (b : incidenceMat T d G F' ≠ 0)
    (c : incidenceMat T d H F ≠ 0) (e : incidenceMat T d H F' ≠ 0) : G = H := by
  by_contra hn
  have hlt : G.val ⊂ G.val ∪ H.val := by
    refine ⟨subset_union_left,fun hu => hn (Subtype.ext ?_)⟩
    exact (eq_of_subset_of_card_le (subset_union_right.trans hu)
      (by rw [G.property.2,H.property.2])).symm
  have hc := card_lt_card hlt
  rw [G.property.2] at hc
  have he := eq_of_subset_of_card_le (union_subset (incident_sub a) (incident_sub c))
    (F.property.2.le.trans hc)
  have he' := eq_of_subset_of_card_le (union_subset (incident_sub b) (incident_sub e))
    (F'.property.2.le.trans hc)
  exact hF (Subtype.ext (he.symm.trans he'))

theorem boundary_comparison (hT : IsComplex T) (hd : 6 ≤ d) (K : Type) [Field K] :
    alpha (d+1) * finrank ℚ ((topBoundary hT d).baseChange ℚ).range ≤
      (finrank K ((topBoundary hT d).baseChange K).range:ℝ) := by
  rw [← matrix_rank,← matrix_rank]
  exact Pivot.compare_ranks _ K (by omega) (tri_entries T d) (column_size T d) (overlap_one T d)
end HomotopyTypes
#print axioms HomotopyTypes.boundary_comparison
