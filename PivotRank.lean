module
public import Deletion
@[expose] public section


/-! A row through k is independent of the rows avoiding k.
The sum identity guarantees a deletion with loss at most one. -/
open Finset Module Submodule
open scoped Classical
namespace Pivot
noncomputable section
variable {I J K : Type} [Field K] [Fintype J] (v : I → J → K)

def space (R : Finset I) := span K (v '' (R : Set I))
def rk (R : Finset I) : ℝ := finrank K (space v R)

omit [Fintype J] in
theorem space_mono {R U : Finset I} (h : R ⊆ U) : space v R ≤ space v U :=
  span_mono (Set.image_mono h)

omit [Fintype J] in
theorem vanishing {R : Finset I} {k : J} (h : ∀ i ∈ R, v i k = 0) :
    space v R ≤ (LinearMap.proj k : (J → K) →ₗ[K] K).ker := by
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

theorem rank_drop {R : Finset I} {k : J} (h : k ∈ cols v R) :
    del v R k ⊂ R ∧ rk v (del v R k) + 1 ≤ rk v R := by
  obtain ⟨i,hi⟩ := (mem_cols _).mp h
  obtain ⟨hr,hn⟩ := (mem_inc _).mp hi
  have hsub : del v R k ⊆ R := filter_subset _ _
  refine ⟨⟨hsub,fun hh => hn ((mem_del _).mp (hh hr)).2⟩,?_⟩
  have hlt : space v (del v R k) < space v R := by
    refine ⟨space_mono v hsub,fun he => hn ?_⟩
    have hm : v i ∈ space v R := subset_span (Set.mem_image_of_mem v hr)
    exact vanishing v (k:=k) (R:=del v R k) (fun i hi => ((mem_del v).mp hi).2) (he hm)
  unfold rk
  exact_mod_cast (show finrank K (space v (del v R k)) + 1 ≤ finrank K (space v R)
    from Submodule.finrank_lt_finrank_of_lt hlt)

theorem rank_pivots (h : overlap v) (R : Finset I) : total v R ≤ rk v R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hne : (cols v R).Nonempty
    · have hsum : ∑ k ∈ cols v R, (total v R - total v (del v R k)) ≤
          ∑ _k ∈ cols v R, (1:ℝ) := by
        rw [sum_const,nsmul_eq_mul,mul_one,← total_loss h R]
        apply le_of_eq
        apply sum_subset (subset_univ _)
        intro k _ hk
        have hd : del v R k = R := by
          refine Subset.antisymm (filter_subset _ _) (fun i hi => (mem_del _).mpr ⟨hi,?_⟩)
          by_contra hn
          exact hk ((mem_cols _).mpr ⟨i,(mem_inc _).mpr ⟨hi,hn⟩⟩)
        rw [hd,sub_self]
      obtain ⟨k,hk,hval⟩ := exists_le_of_sum_le hne hsum
      obtain ⟨hlt,hr⟩ := rank_drop v hk
      linarith only [ih _ hlt,hr,hval]
    · have he (k : J) : inc v R k = ∅ :=
        not_nonempty_iff_eq_empty.mp (fun hk => hne ⟨k,(mem_cols _).mpr hk⟩)
      simp [total,val,he,rk]
end
end Pivot
#print axioms Pivot.rank_pivots
