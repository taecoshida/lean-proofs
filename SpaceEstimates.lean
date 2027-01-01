module
public import Avoidance
@[expose] public section

open Finset HomotopyTypes HomotopyTypes.Blocks
namespace Registers
noncomputable section

variable {n w q p M : ℕ}
def denom (w : ℕ) := 10000 * w^4 * 4^w

theorem sparse (hw : 8 ≤ w) (hq : 2 ≤ q) (hn : 2*q ≤ n-2)
    (hu : 8*w*p*q ≤ n) (hl : n ≤ 32*w*q*(p-1))
    (hM : (n-2-w*p).choose (q-2) ≤ 3*M) :
    (n-2).choose q ≤ denom w * (M * ((p-1)*(p-1))) := by
  have h' : 8*(w*p)*(q-2) ≤ n :=
    (Nat.mul_le_mul_left (8*(w*p)) (Nat.sub_le q 2)).trans (by linarith only [hu])
  have ht : w*p ≤ n-2 := by
    have := Nat.mul_le_mul_left (8*w*p) hq
    have hw₀ : 16*(w*p) ≤ n := by linarith only [this,hu]
    omega
  have hh : 2*(4*(w*p)*(q-2)) ≤ n := by linarith only [h']
  have hk : (n-2).choose (q-2) ≤ 4*M := by
    have := avoid_sparse (by omega : 0 < n-2) ht
      (by omega : 4*(w*p)*(q-2) ≤ n-2)
    omega
  have ha := shift_two hq n
  have hb := Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) hk
  have hw' : 8192*w^2 ≤ denom w := by
    have h1 := Nat.pow_le_pow_right (by omega : 0 < w) (by decide : 2 ≤ 4)
    exact (Nat.mul_le_mul (by decide : 8192 ≤ 10000) h1).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < q^2)
  linarith only [ha,hb,Nat.mul_le_mul_right (M * ((p-1)*(p-1)) * q^2) hw']

theorem dense (hw : 8 ≤ w) (hq : 2 ≤ q) (hn : 2*q ≤ n-2)
    (hw' : 32*w^2 + 4 ≤ n) (hl : n ≤ 16*w^2*q)
    (hM : (n-2-w).choose (q-2) ≤ 3*M) :
    (n-2).choose q ≤ denom w * M := by
  have hh : 4*w ≤ n-2 := by
    have h' : w ≤ w^2 := by nlinarith
    omega
  have hk := (avoid_dense hh (by omega : 2*(q-2) ≤ n-2)).trans
    (Nat.mul_le_mul_left _ hM)
  have ha := shift_two hq n
  have hb := Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) hk
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < q^2)
  unfold denom
  linarith only [ha,hb,show 0 ≤ w^4*4^w*M*q^2 by positivity]

#print axioms sparse
#print axioms dense
end
end Registers
