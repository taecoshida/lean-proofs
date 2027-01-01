module
public import FitColumns
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
namespace Script
variable {R U W I J : Type} {m n k l : ℕ}
open SingleSlot
open SingleSlot.Quantitative
variable (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ)

variable [Fintype I] [Nontrivial I]
theorem slot_cost (hi : ∀ i j, Interlaced (a i j) (b j)) (ha : ∀ i j t, 0 < a i j t)
    (j : Fin k) :
    costSlot b (weights b a) j ≤
      l+1 + (∑ r, (charge b a (.inl (j,r)) + 3)) + ∑ i, (charge b a (.inr (j,i)) + 3) := by
  have hp : (∑ t : K l, price (weights b a j t)) + (∑ _i : I, ∑ _t : K l, 1) ≤
      ∑ i, charge b a (.inr (j,i)) := by
    simp only [price]
    rw [sum_comm,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib,charge]
    refine sum_le_sum fun t _ => ?_
    have h : Nat.log 2 (weights b a j t i) ≤ Nat.log 2 (orders (a i j) t) :=
      Nat.log_mono_right (limits (hi i j) (ha i j) t).2
    omega
  have he : (∑ t, costB b j t) = 6 * ∑ r, Nat.log 2 (b j r) := by
    rw [Fin.sum_univ_succ]; simp [costB,mul_sum]
  have hm : 1 < Fintype.card I := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hm' : Fintype.card I ≤ Fintype.card I * (l+1) := Nat.le_mul_of_pos_right _ (by omega)
  simp only [costSlot,costRow,sum_add_distrib,he,sum_const,card_univ,smul_eq_mul,
    K,Fintype.card_fin,mul_one] at hp ⊢
  simp only [charge,← mul_sum] at hp ⊢
  omega

theorem script_cost (hi : ∀ i j, Interlaced (a i j) (b j)) (ha : ∀ i j t, 0 < a i j t) :
    cost b (weights b a) ≤ k*(l+1)+4 + ∑ c, (charge b a c + 3) := by
  have h := sum_le_sum (s:=univ) fun j _ => slot_cost b a hi ha j
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,Fintype.card_fin,cost] at h ⊢
  rw [Nat.mul_succ k l]
  omega
end Script
end Film
end
#print axioms Film.Script.script_cost
