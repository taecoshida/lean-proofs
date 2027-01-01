module
public import PivotMass
@[expose] public section


/-! Sum the loss from deleting all rows through one column, over all
choices of that column. Pairwise overlap makes the sum exact. -/
open Finset
open scoped Classical
namespace Pivot
noncomputable section
variable {I J K : Type} [Field K] [Fintype J] (v : I → J → K)

def supp (i : I) := univ.filter (fun j => v i j ≠ 0)
def inc (R : Finset I) (j : J) := R.filter (fun i => v i j ≠ 0)
def cols (R : Finset I) := univ.filter (fun j => (inc v R j).Nonempty)
def del (R : Finset I) (k : J) := R.filter (fun i => v i k = 0)
def overlap : Prop :=
  ∀ j k : J, j ≠ k → ∀ i l, v i j ≠ 0 → v i k ≠ 0 → v l j ≠ 0 → v l k ≠ 0 → i = l
def weight (i : I) := (supp v i).card - 1
def val (R : Finset I) (j : J) := mass (weight v) (inc v R j)
def total (R : Finset I) := ∑ j, val v R j

@[simp] theorem mem_supp {i : I} {j : J} : j ∈ supp v i ↔ v i j ≠ 0 := by simp [supp]
omit [Fintype J] in
@[simp] theorem mem_inc {R : Finset I} {i : I} {j : J} :
    i ∈ inc v R j ↔ i ∈ R ∧ v i j ≠ 0 := mem_filter
@[simp] theorem mem_cols {R : Finset I} {j : J} :
    j ∈ cols v R ↔ (inc v R j).Nonempty := by simp [cols]
omit [Fintype J] in
@[simp] theorem mem_del {R : Finset I} {i : I} {k : J} :
    i ∈ del v R k ↔ i ∈ R ∧ v i k = 0 := mem_filter

variable {v} (h : overlap v) (R : Finset I)

include h in
theorem single_loss {j k : J} (hk : k ≠ j) :
    val v R j - val v (del v R k) j =
      ∑ i ∈ inc v R j, if k ∈ supp v i then
        val v R j - mass (weight v) ((inc v R j).erase i) else 0 := by
  by_cases he : ∃ i ∈ inc v R j, v i k ≠ 0
  · obtain ⟨i,hi,hi'⟩ := he
    have u : ∀ l ∈ inc v R j, v l k ≠ 0 → l = i :=
      fun l hl => fun hl' => h j k hk.symm l i ((mem_inc _).mp hl).2 hl' ((mem_inc _).mp hi).2 hi'
    have H : inc v (del v R k) j = (inc v R j).erase i := by
      ext l
      rw [mem_inc,mem_del,mem_erase,mem_inc]
      constructor
      · rintro ⟨⟨hl,hk'⟩,hj⟩
        exact ⟨by rintro rfl; exact hi' hk',hl,hj⟩
      · rintro ⟨hne,hl,hj⟩
        exact ⟨⟨hl,Classical.byContradiction fun hn => hne (u l ((mem_inc _).mpr ⟨hl,hj⟩) hn)⟩,hj⟩
    rw [sum_eq_single_of_mem i hi (fun l hl hn => ite_eq_right (fun hh => hn
      (u l hl ((mem_supp _).mp hh)))),ite_eq_left ((mem_supp _).mpr hi')]
    unfold val; rw [H]
  · push Not at he
    have H : inc v (del v R k) j = inc v R j := by
      ext i
      rw [mem_inc,mem_del,mem_inc]
      exact ⟨fun ⟨⟨hl,_⟩,hj⟩ => ⟨hl,hj⟩,fun ⟨hl,hj⟩ =>
        ⟨⟨hl,he i ((mem_inc _).mpr ⟨hl,hj⟩)⟩,hj⟩⟩
    rw [sum_eq_zero (fun i hi => ite_eq_right (fun hh => (mem_supp _).mp hh (he i hi)))]
    unfold val; rw [H,sub_self]

include h in
theorem column_loss (j : J) :
    ∑ k, (val v R j - val v (del v R k) j) = if j ∈ cols v R then (1:ℝ) else 0 := by
  rw [← add_sum_erase _ _ (mem_univ j)]
  have hj : inc v (del v R j) j = ∅ := by ext; simp [and_assoc]
  have hz : val v (del v R j) j = 0 := by rw [val,hj,empty_mass]
  rw [hz,sub_zero,sum_congr rfl (fun k hk => single_loss h R (mem_erase.mp hk).1),sum_comm]
  have hc (i : I) (hi : i ∈ inc v R j) (a : ℝ) :
      (∑ k ∈ univ.erase j, if k ∈ supp v i then a else 0) = (weight v i:ℝ)*a := by
    rw [← sum_filter, show ((univ.erase j).filter (· ∈ supp v i)) = (supp v i).erase j by
        ext; simp, sum_const,nsmul_eq_mul,card_erase_of_mem ((mem_supp _).mpr ((mem_inc _).mp hi).2)]
    rfl
  rw [sum_congr rfl (fun i hi => hc i hi _)]
  split_ifs with hh
  · exact mass_rec _ _ ((mem_cols _).mp hh)
  · have he := not_nonempty_iff_eq_empty.mp (mt (mem_cols v).mpr hh)
    simp [val,he]

include h in
theorem total_loss : ∑ k, (total v R - total v (del v R k)) = ((cols v R).card:ℝ) := by
  unfold total
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  simp_rw [column_loss h R]
  simp [cols]
end
end Pivot
#print axioms Pivot.total_loss
