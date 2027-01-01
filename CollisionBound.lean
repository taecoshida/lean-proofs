module
public import EventMass
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {w : E → ℝ} {b : ℕ} {δ t : ℝ}

namespace Packing
variable (h : Packing A w b δ)
include h

theorem extras {v : V} {i : E} (hi : v ∈ A i) :
    ∑ j ∈ star A v, w j * (((A i ∩ A j).card:ℝ) - 1) ≤ b * δ := by
  have he (j) (hj : j ∈ star A v) :
      w j * (((A i ∩ A j).card:ℝ) - 1) =
      ∑ u ∈ (A i).erase v, if u ∈ A j then w j else 0 := by
    rw [← sum_filter]
    have hset : ((A i).erase v).filter (· ∈ A j) = (A i ∩ A j).erase v := by
      ext; simp [and_assoc]
    have hmem := mem_inter.mpr ⟨hi,star_mem.mp hj⟩
    rw [hset,sum_const,nsmul_eq_mul,card_erase_of_mem hmem,
      Nat.cast_sub (card_pos.mpr ⟨_,hmem⟩),Nat.cast_one,mul_comm]
  rw [sum_congr rfl he,sum_comm]
  calc
    _ ≤ ∑ _u ∈ (A i).erase v, δ := by
      apply sum_le_sum
      intro u hu
      rw [← sum_filter]
      have hset : (star A v).filter (fun j => u ∈ A j) = star A u ∩ star A v := by
        ext j; simp [and_comm]
      rw [hset]
      exact h.pair _ _ (mem_erase.mp hu).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (card_le_card (erase_subset v (A i))).trans_eq (h.size i)) h.pos

theorem weighted {v : V} {i : E} (hi : v ∈ A i) :
    ∑ j ∈ star A v, w j * (((A i ∩ A j).card:ℝ) - 1 + 4*b^2*δ) ≤
      ((b:ℝ) + 4*b^2)*δ := by
  simp only [mul_add,sum_add_distrib,← sum_mul]
  have hk := mul_le_mul_of_nonneg_right (h.capacity v)
    (show 0 ≤ 4*(b:ℝ)^2*δ by have := h.pos; positivity)
  unfold load at hk
  linarith [h.extras hi]

end Packing
#print axioms Packing.weighted
end
end Nibble
