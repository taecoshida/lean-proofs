module
public import Solution
@[expose] public section

open Finset HomotopyTypes HomotopyTypes.Blocks
namespace Registers
noncomputable section

variable {n k t q : ℕ}
theorem union_estimate (ht : t ≤ n) :
    n * n.choose k ≤ n * (n-t).choose k + t * (n.choose k * k) := by
  cases k with
  | zero => simp
  | succ k =>
    induction t with
    | zero => simp
    | succ t ih =>
      have h : 0 < n := by omega
      have he : n * (n-1).choose k = n.choose (k+1) * (k+1) := by
        simpa only [Nat.sub_add_cancel h] using Nat.add_one_mul_choose_eq (n-1) k
      have hh := Nat.mul_le_mul_left n (Nat.choose_le_choose k (show n-(t+1) ≤ n-1 by omega))
      have hz : (n-t).choose (k+1) = (n-(t+1)).choose k + (n-(t+1)).choose (k+1) := by
        rw [← Nat.choose_succ_succ',show n-(t+1)+1 = n-t by omega]
      have hi := ih (by omega)
      rw [hz,mul_add] at hi
      rw [he] at hh
      rw [add_mul,one_mul]
      omega

theorem avoid_sparse (hn : 0 < n) (ht : t ≤ n) (hp : 4*t*k ≤ n) :
    3 * n.choose k ≤ 4 * (n-t).choose k := by
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [union_estimate (k:=k) ht,Nat.mul_le_mul_right (n.choose k) hp]

theorem avoid_dense (ht : 4*t ≤ n) (hk : 2*k ≤ n) :
    n.choose k ≤ 4^t * (n-t).choose k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he := Nat.choose_mul_succ_eq (n-(t+1)) k
    rw [show n-(t+1)+1=n-t by omega] at he
    have hh : (n-t).choose k ≤ 4 * (n-(t+1)).choose k := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n-t)
      linarith only [he,Nat.mul_le_mul_left ((n-t).choose k)
        (show n-t ≤ 4*(n-t-k) by omega)]
    rw [pow_succ,mul_assoc]
    exact (ih (by omega)).trans (Nat.mul_le_mul_left _ hh)

theorem shift_two (hq : 2 ≤ q) (n : ℕ) :
    (n-2).choose q * q^2 ≤ 2*n^2 * (n-2).choose (q-2) := by
  let m := n-2
  have up (i : ℕ) : m.choose (i+1) * (i+1) ≤ m.choose i * n := by
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by unfold m; omega)
  have h1 := up (q-1)
  have h2 := up (q-2)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h1
  rw [show q-2+1=q-1 by omega] at h2
  have h3 : q ≤ 2*(q-1) := by omega
  change m.choose q * q^2 ≤ 2*n^2 * m.choose (q-2)
  linarith only [Nat.mul_le_mul_right q h1,Nat.mul_le_mul_left (m.choose (q-1)*n) h3,
    Nat.mul_le_mul_right (2*n) h2]

#print axioms avoid_sparse
#print axioms avoid_dense
#print axioms shift_two
end
end Registers
