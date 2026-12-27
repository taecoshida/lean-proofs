import Opposites
import ShortTables

/-! Correctness of the parity pruning. The mass at zero is included
exactly once. The final test uses the unscaled polynomial itself. -/
namespace PteEleven
noncomputable section
open Finset Tables
variable {p : ℕ} [Fact p.Prime]

def model (u v w a b c d x : ZMod p) : ZMod p :=
  u + x^2*(v+x^2*w) + x*(a+x^2*(b+x^2*(c+x^2*d)))

theorem read_dist (k : ℕ) : dist0 p k = lee (k:ZMod p) := (lee_nat _).symm

variable (u v w a b c d : ZMod p) (hp : p = 2*(p/2)+1)
include hp

theorem ev_bound : ev p u.val v.val w.val ≤ weight (model u v w a b c d) := by
  unfold ev weight
  rw [list_range_sum,pair_sum hp,read_dist,ZMod.natCast_zmod_val]
  apply Nat.add_le_add
  · simp [model]
  apply sum_le_sum; intro i _
  dsimp only
  rw [read_dist]
  refine le_trans (le_of_eq ?_) (lee_add _ _)
  congr 1
  unfold model
  push_cast
  simp only [ZMod.natCast_zmod_val]
  ring

theorem ob_bound : ob p a.val b.val c.val d.val ≤ weight (model u v w a b c d) := by
  unfold ob weight
  rw [list_range_sum,pair_sum hp]
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply sum_le_sum; intro i _
  dsimp only
  rw [read_dist]
  refine le_trans (le_of_eq ?_) (lee_sub _ _)
  congr 1
  unfold model
  push_cast
  simp only [ZMod.natCast_zmod_val]
  ring

theorem full_value : full p u.val a.val b.val c.val d.val = weight (model u 0 0 a b c d) := by
  unfold full weight
  rw [list_range_sum,pair_sum hp,read_dist,ZMod.natCast_zmod_val]
  congr 1
  · simp [model]
  apply sum_congr rfl; intro i hi
  dsimp only
  rw [read_dist,read_dist]
  have hn := neg_cast (p:=p) i (mem_range.mp hi)
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,hn,model]
  congr 1 <;> congr 1 <;> ring

theorem reject (h₁ : first p u.val v.val w.val = true)
    (h₂ : second p a.val b.val c.val d.val = true) :
    22 < weight (model u v w a b c d) := by
  by_contra! h
  obtain ⟨hv,hw,hm⟩ := exclusion h₁ h₂
    ((ev_bound u v w a b c d hp).trans h) ((ob_bound u v w a b c d hp).trans h)
  have h1 : v = 0 := (ZMod.val_eq_zero v).mp hv
  have h2 : w = 0 := (ZMod.val_eq_zero w).mp hw
  rw [h1,h2] at h
  rw [full_value u a b c d hp] at hm; omega

end
end PteEleven
#print axioms PteEleven.reject
