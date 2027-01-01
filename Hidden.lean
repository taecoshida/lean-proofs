module
public import Blueprint
public import Torsion
@[expose] public section

noncomputable section
namespace OB.Hidden
open Finset Profile
abbrev Bits (t : ℕ) := Fin t → Bool
abbrev Slot (t : ℕ) := Fin t × Bool
variable {t : ℕ}

def base (i : Fin t) := t + 2*i.val
def e (x : Bits t) (u : Slot t) := base u.1 + if x u.1 then 1 else if u.2 then 2 else 0
def length (u : Slot t) := base u.1 + if u.2 then 3 else 2
abbrev G (x : Bits t) := Family (e x)
def q (x : Bits t) (h : ℕ) (i : Fin t) := min h (e x (i,true)) + min h (e x (i,false))

theorem pair (x : Bits t) (i : Fin t) : e x (i,true) + e x (i,false) = 2 * base i + 2 := by
  cases hi : x i <;> simp [e,hi] <;> omega

theorem budget (x : Bits t) : ∑ u, e x u = 4*t^2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool,pair,base]
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have h : (∑ i : Fin t, i.val) * 2 = t * (t-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id_mul_two]
  rw [Nat.mul_sub, mul_one] at h
  rcases Nat.eq_zero_or_pos t with z|p
  · simp [z]
  · have ht : t ≤ t*t := by nlinarith
    have he : (∑ i : Fin t, i.val) * 2 + t = t*t := by omega
    nlinarith

theorem used : (∑ u : Slot t, length u) = 4*t^2 + 3*t := by
  let x : Bits t := fun _ => false
  have h := budget x
  rw [Fintype.sum_prod_type] at h ⊢
  simp_rw [Fintype.sum_bool] at h ⊢
  have a (i : Fin t) : length (i,true) + length (i,false) = e x (i,true) + e x (i,false) + 3 := by
    simp [length,x,e]; omega
  simp_rw [a]
  rw [sum_add_distrib,h]
  simp [mul_comm]

theorem order (x : Bits t) : Fintype.card (G x) = 2^(4*t^2) := by
  rw [Fintype.card_pi]
  simp only [Z,ZMod.card,prod_pow_eq_pow_sum,budget]

theorem small (x : Bits t) {h : ℕ} (le : h ≤ t) :
    Fintype.card (K h (G x)) = 2^(2*t*h) := by
  rw [torsion]
  have l (u : Slot t) : h ≤ e x u := by unfold e base; omega
  unfold prof
  simp_rw [min_eq_left (l _)]
  simp [Slot,mul_comm 2]

theorem remote (x y : Bits t) (i j : Fin t) (ne : j ≠ i) :
    q x (base i + 1) j = q y (base i + 1) j := by
  have h : j.val ≠ i.val := fun e => ne (Fin.ext e)
  unfold q e base
  cases hx : x j <;> cases hy : y j <;> simp <;> omega

theorem distinguish (x y : Bits t) (a : Nonempty (G x ≃+ G y)) : x = y := by
  funext i
  let h := base i + 1
  have eq : ∑ j, q x h j = ∑ j, q y h j := by
    have p := invariant a.some h
    unfold prof at p
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun u => min h (e y u))] at p
    simp_rw [Fintype.sum_bool] at p
    exact p
  have r : ∑ j ∈ univ.erase i, q x h j = ∑ j ∈ univ.erase i, q y h j :=
    sum_congr rfl (fun j hj => remote x y i j (mem_erase.mp hj).1)
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (q y h) (mem_univ i),r] at eq
  have v := Nat.add_right_cancel eq
  cases hx : x i <;> cases hy : y i <;> simp [h,q,e,hx,hy] at v ⊢

theorem manyBits (t : ℕ) : Fintype.card (Bits t) = 2^t := by simp [Bits]

theorem common (hv : VGeometry) (ht : 1 ≤ t) (n : ℕ)
    (hn : 104*t^2 + 20*t + 1 ≤ n) : Realizes n (fun x : Bits t => G x) := by
  let _ : NeZero t := ⟨by omega⟩
  let d : Bits t → Slot t → ℕ := fun x u => 2^e x u
  have hk (u : Slot t) : 2 ≤ length u := by unfold length; split <;> omega
  have hd (x : Bits t) (u : Slot t) : 0 < d x u ∧ d x u < 2^length u := by
    refine ⟨pow_pos (by decide) _,Nat.pow_lt_pow_right (by decide) ?_⟩
    unfold e length; split_ifs <;> omega
  have bound : cost (Fintype.card (Slot t)) (∑ u : Slot t, length u) ≤ n := by
    rw [used,show Fintype.card (Slot t) = 2*t by simp [Slot,mul_comm]]
    unfold cost
    apply le_trans _ hn
    apply le_trans (Nat.add_le_add_left (min_le_left _ _) _)
    rw [Nat.mul_sub,Nat.mul_one]
    have he : 12*(2*t) ≤ 12*(2*t)*(2*t) := by nlinarith
    have q := Nat.sub_add_cancel he
    nlinarith
  exact realize (fun x u => (hd x u).1)
    (assemble (hv _ _ length n d hk hd bound)) _ (fun _ => ⟨AddEquiv.refl _⟩)
end OB.Hidden
