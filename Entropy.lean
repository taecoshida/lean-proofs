module
public import Shape
@[expose] public section


/-! Entropy estimates uniform in the ambient size. The binomial mass at
the mean is at least 1/(4d) by the first moment and unimodality. -/
namespace VertexCost
noncomputable section
open Finset Real

def mass (n d k : ℕ) := (d:ℝ)^k * ((n:ℝ)-d)^(n-k) * n.choose k
variable {n d k : ℕ}

theorem mass_nn (hd : d ≤ n) (k : ℕ) : 0 ≤ mass n d k := by
  have : (0:ℝ) ≤ (n:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast hd)
  unfold mass; positivity

theorem mass_sum (n d : ℕ) : ∑ k ∈ range (n+1), mass n d k = (n:ℝ)^n := by
  unfold mass
  rw [← add_pow, add_sub_cancel]

theorem mass_mean (n d : ℕ) (h : 0 < n) :
    ∑ k ∈ range (n+1), (k:ℝ) * mass n d k = (d:ℝ)*n^n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, zero_mul,add_zero]
    calc
      _ = (d:ℝ)*(n+1) * ∑ k ∈ range (n+1), (d:ℝ)^k * ((n:ℝ)+1-d)^(n-k) * n.choose k := by
        rw [mul_sum]; apply sum_congr rfl
        intro i _
        have e := congrArg (fun a : ℕ => (a:ℝ)) (Nat.add_one_mul_choose_eq n i)
        push_cast at e
        unfold mass
        rw [Nat.succ_sub_succ_eq_sub, pow_succ]
        push_cast
        linear_combination -((d:ℝ) * d^i * ((n:ℝ)+1-d)^(n-i)) * e
      _ = _ := by rw [← add_pow,add_sub_cancel,pow_succ]; push_cast; ring

theorem mass_step (hk : k < n) :
    mass n d (k+1) * (((k:ℝ)+1)*(n-d:ℝ)) = mass n d k * (((n:ℝ)-k)*d) := by
  have e := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_succ_right_eq n k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk.le] at e
  push_cast at e
  unfold mass
  rw [show n-k = n-(k+1)+1 by omega, pow_succ, pow_succ]
  linear_combination ((d:ℝ) * d^k * ((n:ℝ)-d)^(n-(k+1)+1)) * e

theorem mass_mode (hn : d < n) (hk : k ≤ n) : mass n d k ≤ mass n d d := by
  have hn' : (d:ℝ) < n := by exact_mod_cast hn
  rcases le_total k d with h|h
  · clear hk
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      have hi' : (i:ℝ)+1 ≤ d := by exact_mod_cast hi
      refine le_trans ?_ ih
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((i:ℝ)+1)*(n-d:ℝ) by
        exact mul_pos (by positivity) (by linarith))
      rw [mass_step (hi.trans hn)]
      apply mul_le_mul_of_nonneg_left _ (mass_nn hn.le _)
      nlinarith [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α:=ℝ) n)]
  · induction k,h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have hi' : (d:ℝ) ≤ i := by exact_mod_cast hi
      refine le_trans ?_ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((i:ℝ)+1)*(n-d:ℝ) by
        exact mul_pos (by positivity) (by linarith))
      rw [mass_step (by omega)]
      apply mul_le_mul_of_nonneg_left _ (mass_nn hn.le _)
      nlinarith [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α:=ℝ) n)]

theorem mass_lower (hd : 0 < d) (hn : d < n) :
    (n:ℝ)^n ≤ 4*d*mass n d d := by
  let S := (range (n+1)).filter (· < 2*d)
  have hs : S.card ≤ 2*d := by
    rw [← card_range (2*d)]
    exact card_le_card fun i hi => mem_range.mpr (mem_filter.mp hi).2
  have hb : ∑ i ∈ S, mass n d i ≤ (2:ℝ)*d*mass n d d := by
    refine le_trans (sum_le_card_nsmul S _ (mass n d d) fun i hi =>
      mass_mode hn (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))) ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (mass_nn hn.le _)
  have ht : 2*(d:ℝ)*∑ i ∈ range (n+1), mass n d i ≤
      (∑ i ∈ range (n+1), (i:ℝ)*mass n d i) + 2*d*∑ i ∈ S, mass n d i := by
    unfold S
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs with h
    · exact le_add_of_nonneg_left (mul_nonneg (by positivity) (mass_nn hn.le _))
    · rw [mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_not_gt h)) (mass_nn hn.le _)
  rw [mass_sum,mass_mean n d (by omega)] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  linarith only [ht, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) d)]

theorem mass_identity (hd : 0 < d) (hn : d < n) :
    (d:ℝ)^d * ((n:ℝ)-d)^(n-d) * phi ((n:ℝ)/d)^d = (n:ℝ)^n := by
  have ha : (0:ℝ) < d := by positivity
  have hb : (0:ℝ) < (n:ℝ)-d := sub_pos.mpr (by exact_mod_cast hn)
  have hc : (0:ℝ) < n := ha.trans (by linarith)
  have h : (n:ℝ)/d - 1 = ((n:ℝ)-d)/d := by field_simp
  unfold phi
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow,log_exp,h,log_div hc.ne' ha.ne',log_div hb.ne' ha.ne',
    Nat.cast_sub hn.le]
  field_simp; ring

theorem entropy (hd : 0 < d) (hn : d ≤ n) :
    (n.choose d : ℝ) ≤ phi ((n:ℝ)/d)^d ∧
    phi ((n:ℝ)/d)^d ≤ 4*d*(n.choose d : ℝ) := by
  rcases hn.eq_or_lt with rfl|h
  · rw [div_self (by positivity),phi_one,one_pow,Nat.choose_self,Nat.cast_one]
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact ⟨le_rfl,by linarith⟩
  have hp : (0:ℝ) < (n:ℝ)-d := sub_pos.mpr (by exact_mod_cast h)
  have hq : (0:ℝ) < (d:ℝ)^d * ((n:ℝ)-d)^(n-d) := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hq
    rw [mass_identity hd h,← mass_sum n d]
    exact single_le_sum (fun i _ => mass_nn h.le i) (mem_range.mpr (by omega : d < n+1))
  · apply le_of_mul_le_mul_left _ hq
    rw [mass_identity hd h]
    refine (mass_lower hd h).trans ?_
    unfold mass; exact le_of_eq (by ring)

end
end VertexCost
#print axioms VertexCost.entropy
