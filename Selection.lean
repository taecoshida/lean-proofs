module
public import Seven
public import RankGap
@[expose] public section

/-! Selecting a set of rows with enough rank per column met. -/
open Finset Module Submodule RankGap
open scoped Classical
namespace Pivot
noncomputable section
variable {I J K : Type} [Field K] [Fintype J] {v : I → J → K} {R : Finset I}

theorem small_row (hr : live v R) {i : I} (hi : i ∈ R)
    {c : ℝ} (hc : c * (supp v i).card ≤ 1) : good v R c := by
  have h : cols v {i} = supp v i := by ext j; simp [inc,Finset.Nonempty]
  have hn := hr i hi
  have hne : v i ≠ 0 := by
    obtain ⟨j,hj⟩ := card_pos.mp hn
    exact fun he => (mem_supp _).mp hj (congrFun he j)
  refine ⟨{i},singleton_subset_iff.mpr hi,by rw [h]; exact card_pos.mp hn,?_⟩
  rw [h,rk,space,coe_singleton,Set.image_singleton,finrank_span_singleton hne,Nat.cast_one]
  exact hc

theorem choose_rows (h : overlap v) {s : ℕ} (hs : 7 ≤ s) (hl : light v R s) (hr : live v R)
    (hn : (cols v R).Nonempty) (hm : (cols v R).card ≤ R.card) : good v R (alpha s) := by
  by_cases hb : 11 ≤ s
  · refine ⟨R,Subset.rfl,hn,?_⟩
    have he : alpha s = 0 := by unfold alpha; split_ifs <;> first | rfl | omega
    simp [he,rk]
  let a : ℕ := if s = 7 then 3 else if s = 8 then 2 else 1
  by_cases hh : ∀ i ∈ R, a ≤ weight v i
  · by_cases he : s = 7
    · subst s; exact seven h hl hr hn hm hh
    have hg : alpha s = g a s := by
      unfold a
      interval_cases s <;> first | omega | norm_num [alpha,g,f,fail]
    refine ⟨R,Subset.rfl,hn,?_⟩
    have ha : 0 ≤ alpha s := by unfold alpha; split_ifs <;> norm_num
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) ha) ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const,hg]
    exact (sum_le_sum (fun i hi => g_mono s (hh i hi))).trans
      (row_estimate h (by omega) hl hr)
  · push Not at hh
    obtain ⟨i,hi,hlt⟩ := hh
    apply small_row hr hi
    have hcard : ((supp v i).card:ℝ) ≤ a := by
      exact_mod_cast (show (supp v i).card ≤ a by unfold weight at hlt; omega)
    refine le_trans (mul_le_mul_of_nonneg_left hcard
      (show 0 ≤ alpha s by unfold alpha; split_ifs <;> norm_num)) ?_
    unfold a; interval_cases s <;> norm_num [alpha]
end
end Pivot
#print axioms Pivot.choose_rows
