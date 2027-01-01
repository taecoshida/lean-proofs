module
public import Prefix
@[expose] public section

open Finset Ordered
open scoped Classical
namespace Unpin
noncomputable section
variable {n k d : ℕ} {U : Type} [Fintype U] {a : Fin n → Obs n Bool U} (p : unitInterval) (q : Prob U)


omit [Fintype U] in
theorem walk (hk : k ≤ n) (f : Obs n Bool U) (x) :
    error k f x ≤ k * ∑ i : Fin k, stepCost f (Fin.castLE hk i) x := by
  let g := fun j => f (force x j)
  have he : ∑ i : Fin k, (g (i.val+1) - g i.val) = g k - g 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => g (i+1) - g i),sum_range_sub]
  have hb := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i : Fin k => g (i.val+1) - g i.val)
  rw [he,card_univ,Fintype.card_fin,sub_sq_comm] at hb
  exact hb

theorem term_pos (ha : ∀ i, bit (a i)) (f : Obs n Bool U) (i : Fin n) :
    0 ≤ E (iid n p) q (a i * localVar (iid n p) i f) := by
  apply pos
  intro x
  rw [Pi.mul_apply]
  exact mul_nonneg (by rcases ha i x with h|h <;> simp [h]) (local_pos p i f x)

theorem motion (ha : legal a) (hk : k ≤ n) (f : Obs n Bool U) :
    (p:ℝ)^k * E (iid n p) q (error k f) ≤ k * energy (iid n p) q a f := by
  let e := Fin.castLEEmb hk
  have hu : E (iid n p) q (error k f) ≤
      (k:ℝ) * ∑ i, E (iid n p) q (stepCost f (e i)) := by
    rw [← map_sum]
    conv_rhs => rw [← smul_eq_mul,← map_smul]
    apply mono
    intro x
    simp only [Pi.smul_apply,smul_eq_mul,Obs,Finset.sum_apply]
    exact walk hk f x
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg p.property.1 _)).trans ?_
  rw [mul_left_comm,mul_sum,energy]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map e))
    (fun i _ _ => term_pos p q ha.1 f i))
  rw [sum_map]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.property.1 p.property.2
    (show (e i).val+1 ≤ k from i.isLt))
    (pos _ _ (fun _ => sq_nonneg _))).trans (force_step p q ha f (e i))

theorem split_variance (k : ℕ) (f : Obs n Bool U) :
    variance (iid n p) q f ≤ 2 * E (iid n p) q (error k f) +
      2 * variance (iid n p) q (restricted k f) := by
  let h := restricted k f
  let z := E (iid n p) q h
  let c := center (iid n p) q h
  have hx (x) : (f x - z)^2 ≤ ((2:ℝ) • error k f + (2:ℝ) • (c*c)) x := by
    change (f x - z)^2 ≤ 2 * (f x - h x)^2 + 2*((h x-z)*(h x-z))
    nlinarith [sq_nonneg (f x - 2*h x + z)]
  refine (deviation p q f z).trans ((mono (iid n p) q hx).trans_eq ?_)
  rw [map_add,map_smul,map_smul]
  rfl

theorem unpin (ha : legal a) (hk : k ≤ n) (f : Obs n Bool U) {C : ℝ} (hc : 0 ≤ C)
    (h : variance (iid n p) q (restricted k f) ≤
      C * energy (iid n p) q (fun i => restricted k (a i)) (restricted k f)) :
    (p:ℝ)^k * variance (iid n p) q f ≤
      2*(k+C)*energy (iid n p) q a f := by
  have hp := pow_nonneg p.property.1 k
  linarith only [mul_le_mul_of_nonneg_left (split_variance p q k f) hp,motion p q ha hk f,
    mul_le_mul_of_nonneg_left h hp,mul_le_mul_of_nonneg_left (restricted_energy p q ha.1 k f) hc]

#print axioms motion
#print axioms unpin
end
end Unpin
