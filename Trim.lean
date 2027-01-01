module
public import LoadError
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {w : E → ℝ} {b : ℕ} {δ t : ℝ}

/-! Reduce weights at overloaded vertices, charging the lost mass
    only to those vertices. -/
def excess (A : E → Finset V) (z : E → ℝ) (v : V) := max 0 (load A z v - 1)
def trim (A : E → Finset V) (z : E → ℝ) (i : E) :=
  z i * max 0 (1 - ∑ v ∈ A i, excess A z v)

variable {z : E → ℝ}
omit [DecidableEq E] in
theorem over_pos (v : V) : 0 ≤ excess A z v := le_max_left _ _
omit [DecidableEq E] in
theorem trim_pos (hz : ∀ i, 0 ≤ z i) (i : E) :
    0 ≤ trim A z i := mul_nonneg (hz i) (le_max_left _ _)

omit [DecidableEq E] in
theorem trim_le (hz : ∀ i, 0 ≤ z i) (i : E) : trim A z i ≤ z i :=
  mul_le_of_le_one_right (hz i) (max_le zero_le_one
    (sub_le_self _ (sum_nonneg (fun _ _ => over_pos _))))

omit [DecidableEq E] in
theorem trim_capacity (hz : ∀ i, 0 ≤ z i) (v : V) : load A (trim A z) v ≤ 1 := by
  have h : load A (trim A z) v ≤ load A z v * max 0 (1 - excess A z v) := by
    unfold load
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
      (sub_le_sub_left (single_le_sum (f:=excess A z) (fun _ _ => over_pos _) (star_mem.mp hi)) _))
      (hz i)
  refine h.trans ?_
  rcases le_total (1 - excess A z v) 0 with he|he
  · rw [max_eq_left he,mul_zero]; exact zero_le_one
  rw [max_eq_right he]
  have hh : load A z v ≤ 1 + excess A z v := by
    linarith [show load A z v - 1 ≤ excess A z v from le_max_right _ _]
  exact (mul_le_mul_of_nonneg_right hh he).trans (by nlinarith [sq_nonneg (excess A z v)])

omit [DecidableEq E] in
theorem trim_cost [Fintype V] {c : ℝ} (hz : ∀ i, 0 ≤ z i) (hc : ∀ v, load A z v ≤ c) :
    (∑ i, z i) - c * (∑ v, excess A z v) ≤ ∑ i, trim A z i := by
  have h : (∑ v, ∑ i ∈ star A v, z i * excess A z v) ≤ c * ∑ v, excess A z v := by
    rw [mul_sum]
    apply sum_le_sum
    intro v _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc v) (over_pos _)
  rw [swap_sum (A:=A) (fun v i => z i * excess A z v)] at h
  refine (sub_le_sub_left h _).trans ?_
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  calc
    _ = z i * (1 - ∑ v ∈ A i, excess A z v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (hz i)

variable [Fintype V]
def trimmed (A : E → Finset V) (w : E → ℝ) (b : ℕ) (t : ℝ) (x : State V E) :=
  trim A (raw A w b t x)

namespace Packing
variable (h : Packing A w b δ)
include h
theorem step (t : ℝ) (x : State V E) :
    Packing A (trimmed A w b t x) b (factor b t * δ) := by
  refine ⟨h.size,trim_pos (h.raw_nonneg t x),trim_capacity (h.raw_nonneg t x),?_,
    mul_nonneg (factor_pos b t).le h.pos⟩
  intro u v huv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.pair u v huv) (factor_pos b t).le)
  rw [mul_sum]
  exact sum_le_sum (fun i _ => (trim_le (A:=A) (h.raw_nonneg t x) i).trans (h.raw_le t x i))

end Packing
#print axioms trim_cost
#print axioms Packing.step
end
end Nibble
