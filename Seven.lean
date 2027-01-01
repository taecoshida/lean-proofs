module
public import RowBounds
@[expose] public section


/-! The three regimes in the borderline case. All slopes, intercepts
and row scores are evaluated by exact arithmetic. -/
open Finset
open scoped Classical
namespace Pivot
noncomputable section
variable {I J K : Type} [Field K] [Fintype J] {v : I → J → K} {R U : Finset I}

def good (v : I → J → K) (R : Finset I) (c : ℝ) :=
  ∃ U ⊆ R, (cols v U).Nonempty ∧ c * (cols v U).card ≤ rk v U

theorem cols_sub (v : I → J → K) (hu : U ⊆ R) : cols v U ⊆ cols v R := by
  intro j hj
  obtain ⟨i,hi⟩ := (mem_cols _).mp hj
  exact (mem_cols _).mpr ⟨i,filter_subset_filter _ hu hi⟩

theorem good_of_many (hr : live v R) (hu : U ⊆ R) (hh : 0 < (U.card:ℝ))
    {c : ℝ} (he : c * (cols v U).card ≤ rk v U) : good v R c := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by exact_mod_cast hh)
  obtain ⟨j,hj⟩ := card_pos.mp (hr i (hu hi))
  exact ⟨U,hu,⟨j,(mem_cols _).mpr ⟨i,(mem_inc _).mpr ⟨hi,(mem_supp _).mp hj⟩⟩⟩,he⟩

theorem incidence_four (h4 : ∀ i ∈ R, 3 ≤ weight v i) (hu : U ⊆ R) :
    4 * (U.card:ℝ) ≤ ∑ i ∈ U, ((supp v i).card:ℝ) := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  have h := h4 i (hu hi)
  unfold weight at h
  exact_mod_cast (show 4 ≤ (supp v i).card by omega)

theorem regimes (a : ℕ) :
    247727/744744 + (if a ≤ 4 then (218531/672945 - 247727/744744) else 0) +
    (if a = 3 then (23789/76076 - 218531/672945) else 0) ≤ g a 7 ∨ a < 3 := by
  by_cases h : 5 ≤ a
  · left
    rw [ite_eq_right (by omega : ¬a ≤ 4),ite_eq_right (by omega : a ≠ 3)]
    apply le_trans _ (g_mono 7 h)
    norm_num [g,f,fail]
  interval_cases a <;> norm_num [g,f,fail]

theorem seven (h : overlap v) (hl : light v R 7) (hr : live v R)
    (hn : (cols v R).Nonempty) (hm : (cols v R).card ≤ R.card)
    (h4 : ∀ i ∈ R, 3 ≤ weight v i) : good v R (1271/4000) := by
  let X := R.filter (fun i => weight v i = 3)
  let Z := R.filter (fun i => weight v i ≤ 4)
  have hx : X ⊆ R := filter_subset _ _
  have hz : Z ⊆ R := filter_subset _ _
  have hpos : 0 < (R.card:ℝ) := by exact_mod_cast hn.card_pos.trans_le hm
  have hcard : ((cols v R).card:ℝ) ≤ R.card := by exact_mod_cast hm
  by_cases hX : 3/5 * (R.card:ℝ) ≤ X.card
  · refine good_of_many hr hx (by linarith) ?_
    have hbound := affine_estimate h (light_sub hl hx) 3
      (fun _ hi => (mem_filter.mp hi).2.le) (17429/86944) (4307/86944)
      (by intro r ha hb; interval_cases r <;> norm_num [f,fail])
    have hle : ((cols v X).card:ℝ) ≤ (cols v R).card := by exact_mod_cast card_le_card (cols_sub v hx)
    linarith only [hbound,incidence_four h4 hx,hX,hle,hcard,hpos]
  by_cases hZ : 24/25 * (R.card:ℝ) ≤ Z.card
  · refine good_of_many hr hz (by linarith) ?_
    have hbound := affine_estimate h (light_sub hl hz) 4
      (fun _ hi => (mem_filter.mp hi).2) (227207/1442025) (61198/1442025)
      (by intro r ha hb; interval_cases r <;> norm_num [f,fail])
    have hle : ((cols v Z).card:ℝ) ≤ (cols v R).card := by exact_mod_cast card_le_card (cols_sub v hz)
    linarith only [hbound,incidence_four h4 hz,hZ,hle,hcard,hpos]
  refine ⟨R,Subset.rfl,hn,?_⟩
  have ht := (sum_le_sum (s:=R) (fun i hi => (regimes (weight v i)).resolve_right
    (not_lt.mpr (h4 i hi)))).trans (row_estimate h (by decide : 0 < 7) hl hr)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at ht
  unfold X at hX; unfold Z at hZ
  linarith only [hX,hZ,ht,hpos,hcard]
end
end Pivot
#print axioms Pivot.seven
