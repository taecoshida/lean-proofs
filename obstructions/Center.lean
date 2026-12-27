import ProfileTests

/-! Normalize by an affine permutation of the input residues. The
exponents 5 and 7 both have inverse 13 in the respective exponent
groups. No symmetry of the multisets is used. -/
namespace PteEleven
open Polynomial Finset LargePrimes
set_option maxHeartbeats 1500000

theorem no13 {S T : Multiset (ZMod 13)} {c : ZMod 13}
    (hS : S.card = 11) (hT : T.card = 11)
    (e : rootPoly S - rootPoly T = C c) (hc : c ≠ 0) : False := by
  obtain ⟨a,h0,ha⟩ := high_degree (by decide : 11 ≤ 13) hS hT e
  have hz : a 0 ≠ 0 := by rw [h0]; exact mul_ne_zero (by decide) hc
  let t : ZMod 13 := 0
  let u := (a 0)⁻¹
  have hu : u ≠ 0 := inv_ne_zero hz
  have hpow : u * a 0 = 1 := inv_mul_cancel₀ hz
  let b0 := (a 1 + a 0*t)
  have he : (fun x => imbalance S T (t+u*x)) = model b0 0 0 1 0 0 0 := by
    funext x
    rw [ha]
    unfold model b0
    norm_num [sum_range_succ]
    linear_combination x^1 * hpow
  have hl := shift_weight (imbalance S T) t hu
  rw [he] at hl
  exact (check13 b0).not_ge (hl.le.trans (small_weight hS hT))

theorem no17 {S T : Multiset (ZMod 17)} {c : ZMod 17}
    (hS : S.card = 11) (hT : T.card = 11)
    (e : rootPoly S - rootPoly T = C c) (hc : c ≠ 0) : False := by
  obtain ⟨a,h0,ha⟩ := high_degree (by decide : 11 ≤ 17) hS hT e
  have hz : a 0 ≠ 0 := by rw [h0]; exact mul_ne_zero (by decide) hc
  let t := -(a 1) / (5*a 0)
  let u := (a 0)⁻¹ ^ 13
  have hu : u ≠ 0 := pow_ne_zero _ (inv_ne_zero hz)
  have ht : 5*a 0*t + a 1 = 0 := by
    unfold t; rw [mul_div_cancel₀ _ (mul_ne_zero (by decide : (5:ZMod 17) ≠ 0) hz),neg_add_cancel]
  have hpow : u^5 * a 0 = 1 := by
    have h := ZMod.pow_card_sub_one_eq_one (inv_ne_zero hz)
    unfold u
    rw [← pow_mul,show 13*5=(17-1)*4+1 by decide,pow_succ,pow_mul,h,one_pow,one_mul,inv_mul_cancel₀ hz]
  let b0 := (a 5 + a 4*t + a 3*t^2 + a 2*t^3 + a 1*t^4 + a 0*t^5)
  let b1 := u*(a 4 + 2*a 3*t + 3*a 2*t^2 + 4*a 1*t^3 + 5*a 0*t^4)
  let b2 := u^2*(a 3 + 3*a 2*t + 6*a 1*t^2 + 10*a 0*t^3)
  let b3 := u^3*(a 2 + 4*a 1*t + 10*a 0*t^2)
  have he : (fun x => imbalance S T (t+u*x)) = model b0 b2 0 b1 b3 1 0 := by
    funext x
    rw [ha]
    unfold model b0 b2 b1 b3
    norm_num [sum_range_succ]
    linear_combination x^5 * hpow + (u*x)^4 * ht
  have hl := shift_weight (imbalance S T) t hu
  rw [he] at hl
  exact (check17 b0 b2 b1 b3).not_ge (hl.le.trans (small_weight hS hT))

theorem no19 {S T : Multiset (ZMod 19)} {c : ZMod 19}
    (hS : S.card = 11) (hT : T.card = 11)
    (e : rootPoly S - rootPoly T = C c) (hc : c ≠ 0) : False := by
  obtain ⟨a,h0,ha⟩ := high_degree (by decide : 11 ≤ 19) hS hT e
  have hz : a 0 ≠ 0 := by rw [h0]; exact mul_ne_zero (by decide) hc
  let t := -(a 1) / (7*a 0)
  let u := (a 0)⁻¹ ^ 13
  have hu : u ≠ 0 := pow_ne_zero _ (inv_ne_zero hz)
  have ht : 7*a 0*t + a 1 = 0 := by
    unfold t; rw [mul_div_cancel₀ _ (mul_ne_zero (by decide : (7:ZMod 19) ≠ 0) hz),neg_add_cancel]
  have hpow : u^7 * a 0 = 1 := by
    have h := ZMod.pow_card_sub_one_eq_one (inv_ne_zero hz)
    unfold u
    rw [← pow_mul,show 13*7=(19-1)*5+1 by decide,pow_succ,pow_mul,h,one_pow,one_mul,inv_mul_cancel₀ hz]
  let b0 := (a 7 + a 6*t + a 5*t^2 + a 4*t^3 + a 3*t^4 + a 2*t^5 + a 1*t^6 + a 0*t^7)
  let b1 := u*(a 6 + 2*a 5*t + 3*a 4*t^2 + 4*a 3*t^3 + 5*a 2*t^4 + 6*a 1*t^5 + 7*a 0*t^6)
  let b2 := u^2*(a 5 + 3*a 4*t + 6*a 3*t^2 + 10*a 2*t^3 + 15*a 1*t^4 + 21*a 0*t^5)
  let b3 := u^3*(a 4 + 4*a 3*t + 10*a 2*t^2 + 20*a 1*t^3 + 35*a 0*t^4)
  let b4 := u^4*(a 3 + 5*a 2*t + 15*a 1*t^2 + 35*a 0*t^3)
  let b5 := u^5*(a 2 + 6*a 1*t + 21*a 0*t^2)
  have he : (fun x => imbalance S T (t+u*x)) = model b0 b2 b4 b1 b3 b5 1 := by
    funext x
    rw [ha]
    unfold model b0 b2 b4 b1 b3 b5
    norm_num [sum_range_succ]
    linear_combination x^7 * hpow + (u*x)^6 * ht
  have hl := shift_weight (imbalance S T) t hu
  rw [he] at hl
  exact (check19 b0 b2 b4 b1 b3 b5).not_ge (hl.le.trans (small_weight hS hT))
end PteEleven
#print axioms PteEleven.no13
#print axioms PteEleven.no17
#print axioms PteEleven.no19
