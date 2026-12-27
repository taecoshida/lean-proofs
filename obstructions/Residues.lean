import PowerTrace

/-! Multiplicity differences as a low-degree polynomial. -/
namespace PteEleven
noncomputable section
open Finset Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem delta (a b : ZMod p) :
    (∑ i ∈ range p, a^i * b^(p-1-i)) = if a = b then 0 else 1 := by
  split
  · subst b
    rw [geom_sum₂_self,ZMod.natCast_self,zero_mul]
  · rename_i he
    apply mul_right_cancel₀ (sub_ne_zero.mpr he)
    rw [geom_sum₂_mul,ZMod.pow_card,ZMod.pow_card,one_mul]

theorem interpolate (S : Multiset (ZMod p)) (x : ZMod p) :
    (S.count x:ZMod p) = S.card - ∑ i ∈ range p, moment S i * x^(p-1-i) := by
  induction S using Multiset.induction_on with
  | empty => simp [moment]
  | cons a S ih =>
    have e (i : ℕ) : moment (a ::ₘ S) i = a^i + moment S i := by simp [moment]
    rw [Multiset.count_cons,Multiset.card_cons,Nat.cast_succ]
    simp only [e,add_mul,sum_add_distrib,delta]
    by_cases he : a = x
    · subst a; simp [ih]; ring
    · simp [he,Ne.symm he,ih]; ring

def imbalance (S T : Multiset (ZMod p)) (x : ZMod p) := (S.count x:ZMod p) - T.count x

theorem high_degree {S T : Multiset (ZMod p)} {c : ZMod p}
    (hp : 11 ≤ p) (hS : S.card = 11) (hT : T.card = 11)
    (e : rootPoly S - rootPoly T = C c) :
    ∃ a : ℕ → ZMod p, a 0 = 11*c ∧ ∀ x, imbalance S T x =
      ∑ i ∈ range (p-11), a i*x^(p-12-i) := by
  obtain ⟨hm,hn⟩ := moments hS hT e
  refine ⟨fun i => moment T (11+i) - moment S (11+i),?_,?_⟩
  · simp only [Nat.add_zero]; rw [← neg_sub,hn,neg_mul,neg_neg]
  intro x
  unfold imbalance
  rw [interpolate,interpolate,hS,hT,sub_sub_sub_cancel_left,← sum_sub_distrib]
  conv_lhs => arg 1; rw [show p=11+(p-11) by omega]
  rw [sum_range_add]
  have hl : ∑ i ∈ range 11, (moment T i * x^(p-1-i) - moment S i * x^(p-1-i)) = 0 :=
    sum_eq_zero fun i hi => by rw [hm i (mem_range.mp hi),sub_self]
  rw [hl,zero_add]
  exact sum_congr rfl fun i _ => by rw [sub_mul,show p-1-(11+i) = p-12-i by omega]

def lee (x : ZMod p) : ℕ := min x.val (p-x.val)
def weight (f : ZMod p → ZMod p) := ∑ x, lee (f x)

theorem lee_nat (x : ℕ) : lee (x:ZMod p) = min (x%p) (p-x%p) := by
  rw [lee,ZMod.val_natCast]

@[simp] theorem lee_neg (x : ZMod p) : lee (-x) = lee x := by
  by_cases hx : x = 0
  · simp [hx]
  have : NeZero x := ⟨hx⟩
  unfold lee; rw [ZMod.val_neg_of_ne_zero]; have := ZMod.val_lt x; omega

theorem lee_add (x y : ZMod p) : lee (x+y) ≤ lee x + lee y := by
  unfold lee
  have := ZMod.val_lt x
  have := ZMod.val_lt y
  rcases lt_or_ge (x.val+y.val) p with h|h
  · rw [ZMod.val_add_of_lt h]; omega
  · rw [ZMod.val_add_of_le h]; omega

theorem lee_sub (x y : ZMod p) : lee (x-y) ≤ lee x + lee y := by
  simpa [sub_eq_add_neg] using lee_add x (-y)

theorem small_weight {S T : Multiset (ZMod p)} (hS : S.card = 11) (hT : T.card = 11) :
    weight (imbalance S T) ≤ 22 := by
  have hl (n : ℕ) : lee (n:ZMod p) ≤ n := by rw [lee_nat]; exact (min_le_left _ _).trans (Nat.mod_le _ _)
  calc
    _ ≤ ∑ x : ZMod p, (S.count x + T.count x) := by
      apply sum_le_sum; intro x _
      exact (lee_sub _ _).trans (Nat.add_le_add (hl _) (hl _))
    _ = 22 := by rw [sum_add_distrib,sum_count,sum_count,hS,hT]

theorem shift_weight (f : ZMod p → ZMod p) (t : ZMod p) {u : ZMod p} (hu : u ≠ 0) :
    weight (fun x => f (t+u*x)) = weight f := by
  let e := (Equiv.mulLeft₀ u hu).trans (Equiv.addLeft t)
  exact Equiv.sum_comp e (fun x => lee (f x))

end
end PteEleven
#print axioms PteEleven.high_degree
#print axioms PteEleven.small_weight
