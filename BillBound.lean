module
public import OpenSet
@[expose] public section

open Finset Ordered
open scoped Classical
namespace Unpin
noncomputable section
variable {n k d : ℕ} {U : Type} [Fintype U] {a : Fin n → Obs n Bool U} (p : unitInterval) (q : Prob U)


theorem bill_bound (ha : ∀ i, bit (a i)) (hb : ∀ i, blind i (a i))
    (f : Obs n Bool U) {W : Finset (Fin n)} {V : ℕ} (hv : W.card ≤ V) :
    (p:ℝ)^(V+1) * E (iid n p) q (bill a f W) ≤
      (2:ℝ)^V * ∑ i ∈ W, E (iid n p) q (a i * localVar (iid n p) i f) := by
  let L := fun i => E (iid n p) q (a i * localVar (iid n p) i f)
  have hn : 0 ≤ ∑ i ∈ W, L i := sum_nonneg fun _ _ => term_pos p q ha _ _
  calc
    _ ≤ ∑ _S ∈ W.powerset, ∑ i ∈ W, L i := by
      rw [bill,map_sum,mul_sum]
      refine sum_le_sum fun S hS => ?_
      rw [map_sum,mul_sum]
      refine sum_le_sum fun i _ => ?_
      dsimp [L]
      rw [pow_succ',mul_assoc,weighted p q i _ (hb i)]
      apply mul_le_mul_of_nonneg_left _ p.property.1
      have hp := price_pos ha f i
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.property.1 p.property.2
        ((card_le_card (mem_powerset.mp hS)).trans hv))
        (pos (iid n p) q (fun _ => hp _))).trans (opened_cost p q S _ hp)
    _ ≤ _ := by
      rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hv) hn

theorem congestion {W : Fin n → Finset (Fin n)} {V : ℕ}
    (h : ∀ j, #{i | j ∈ W i} ≤ V) {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) :
    ∑ i, ∑ j ∈ W i, L j ≤ (V:ℝ) * ∑ j, L j := by
  have he (i) : ∑ j ∈ W i, L j = ∑ j, if j ∈ W i then L j else 0 := by
    rw [← sum_filter]; simp
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h j) (hL j)

#print axioms bill_bound
#print axioms congestion
end
end Unpin
