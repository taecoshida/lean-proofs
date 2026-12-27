import GSupportLower
import Mathlib.Tactic

/-!
2612.05144v3, Theorem 1C. Use the GQ.Profile and GQ.Lines definitions
from the pinned line-sum project. A saturated axis line and the exact
lower bound for support hold in arbitrary dimension.
-/
namespace GQ
open Finset

namespace CriticalSupport
variable {q : ℕ} {m H : ℤ}

def pos (v : Fin q → ℤ) := univ.filter (fun t => 0 < v t)
def negs (v : Fin q → ℤ) := univ.filter (fun t => v t < 0)
def nz (v : Fin q → ℤ) := univ.filter (fun t => v t ≠ 0)

def Saturated (v : Fin q → ℤ) (m H : ℤ) : Prop :=
  (pos v).card = (q-1)/2 ∧ (negs v).card = (q-1)/2+1 ∧
  (∀ t ∈ pos v, v t = H) ∧ (∀ t ∈ negs v, v t = -m)

theorem split_card (v : Fin q → ℤ) :
    (nz v).card = (pos v).card + (negs v).card := by
  have hu : nz v = pos v ∪ negs v := by
    ext t
    simp [nz, pos, negs]
    omega
  have hd : Disjoint (pos v) (negs v) := by
    apply disjoint_left.mpr
    intro t ht ht'
    simp [pos, negs] at ht ht'
    omega
  rw [hu, card_union_of_disjoint hd]

theorem saturate (v : Fin q → ℤ) (hz : ∑ t, v t = 0)
    (hs : ∑ t, (v t).sign < 0) (hb : ∀ t, v t = 0 ∨ (m ≤ |v t| ∧ |v t| ≤ H))
    (hm : 0 < m) (hH : m < H)
    (he : (((q-1)/2 : ℕ) : ℤ) * H = ((((q-1)/2 : ℕ) : ℤ)+1) * m) :
    Saturated v m H := by
  have sig : (∑ t, (v t).sign) = ((pos v).card:ℤ) - (negs v).card := by
    calc
      _ = (∑ t ∈ pos v, (1:ℤ)) - ∑ t ∈ negs v, (1:ℤ) := by
        rw [pos, negs, sum_filter, sum_filter, ← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rcases lt_trichotomy (v i) 0 with ht | ht | ht
        · simp [Int.sign_eq_neg_one_of_neg ht, ht, not_lt_of_ge ht.le]
        · simp [ht]
        · simp [Int.sign_eq_one_of_pos ht, ht, not_lt_of_ge ht.le]
      _ = _ := by simp
  have bal : (∑ i ∈ pos v, v i) = ∑ i ∈ negs v, -v i := by
    rw [sum_neg_distrib, eq_neg_iff_add_eq_zero, pos, negs, sum_filter, sum_filter,
      ← sum_add_distrib, ← hz]
    apply sum_congr rfl
    intro i _
    split_ifs <;> omega
  have ub (i) (hi : i ∈ pos v) : v i ≤ H := by
    have h := (mem_filter.mp hi).2
    have b := hb i
    rw [abs_of_pos h] at b
    omega
  have lb (i) (hi : i ∈ negs v) : m ≤ -v i := by
    have h := (mem_filter.mp hi).2
    have b := hb i
    rw [abs_of_neg h] at b
    omega
  have lo := sum_le_sum lb
  have up := sum_le_sum ub
  have hmul : ((negs v).card:ℤ) * m ≤ (pos v).card * H := by
    simpa using lo.trans (bal.symm.le.trans up)
  have n := split_card v
  have nc : (nz v).card ≤ q := by simpa using card_le_univ (nz v)
  have p : (pos v).card = (q-1)/2 := by
    have h₁ : ((pos v).card:ℤ)+1 ≤ (negs v).card := by omega
    by_contra hp
    have h₂ : ((pos v).card:ℤ) < (((q-1)/2 : ℕ) : ℤ) := by omega
    nlinarith only [he, hmul, mul_le_mul_of_nonneg_right h₁ hm.le,
      mul_pos (sub_pos.mpr h₂) (sub_pos.mpr hH)]
  have pn : (negs v).card = (q-1)/2 + 1 := by
    rw [p, he] at hmul
    have h₁ := le_of_mul_le_mul_right hmul hm
    omega
  have eq : (∑ _ ∈ negs v, m) = ∑ _ ∈ pos v, H := by
    simp only [sum_const, nsmul_eq_mul, pn, p, Nat.cast_add, Nat.cast_one]
    exact he.symm
  refine ⟨p, pn, ?_, ?_⟩
  · exact (sum_eq_sum_iff_of_le ub).mp (le_antisymm up (eq.ge.trans (lo.trans bal.symm.le)))
  · have r := (sum_eq_sum_iff_of_le lb).mp (le_antisymm lo (bal.symm.le.trans (up.trans eq.ge)))
    intro i hi
    have hi' := r i hi
    omega

theorem unequal {D : ℕ} {f : Grid q (Fin D) → ℤ} (hp : Profile m H f)
    (hm : 0 < m) (hH : m < H) :
    ∃ i x, (∑ t, (f (Function.update x i t)).sign) ≠ 0 := by
  obtain ⟨_, hc, _, ⟨y,hy⟩, ⟨z,hz⟩, _⟩ := hp
  by_contra! h
  have hs : Lines (fun x => ((f x).sign : ℚ)) := by
    intro j x
    simpa using congrArg (fun a : ℤ => (a : ℚ)) (h j x)
  have hsupp : Q4.Supported (fun x => (f x : ℚ)) (fun x => ((f x).sign : ℚ)) := by
    intro x hx
    have hx' : f x = 0 := by simpa using hx
    simp [hx']
  obtain ⟨k,hk⟩ := hc.2.2 _ hs hsupp
  have he : (f z).sign * f y = (f y).sign * f z := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, Int.cast_mul, hk z, hk y]
    ring
  have hyy : f y ≠ 0 := by intro h0; simp [h0] at hy; omega
  have hzz : f z ≠ 0 := by intro h0; simp [h0] at hz; omega
  have a := congrArg abs he
  rw [abs_mul, abs_mul, Int.abs_sign_of_ne_zero hyy, Int.abs_sign_of_ne_zero hzz,
    one_mul, one_mul, hy, hz] at a
  omega

theorem critical_line {D : ℕ} {f : Grid q (Fin D) → ℤ}
    (hp : Profile m H f) (hm : 0 < m)
    (he : (((q-1)/2 : ℕ) : ℤ) * H = ((((q-1)/2 : ℕ) : ℤ)+1) * m) :
    ∃ i x, let v := fun t => f (Function.update x i t)
           (Saturated v m H ∨ Saturated (-v) m H) ∧ (nz v).card = 2*((q-1)/2)+1 := by
  have hH : m < H := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (((q-1)/2 : ℕ) : ℤ) by omega)]
  obtain ⟨i,x,hx⟩ := unequal hp hm hH
  let v := fun t => f (Function.update x i t)
  have hb : ∀ t, v t = 0 ∨ (m ≤ |v t| ∧ |v t| ≤ H) := fun t => hp.2.2.2.2.2 _
  have hz : ∑ t, v t = 0 := hp.1 i x
  refine ⟨i, x, ?_⟩
  change (Saturated v m H ∨ Saturated (-v) m H) ∧ (nz v).card = _
  rcases lt_or_gt_of_ne hx with ht | ht
  · have a := saturate v hz ht hb hm hH he
    refine ⟨Or.inl a, ?_⟩
    rw [split_card, a.1, a.2.1]
    omega
  · have ht' : 0 < ∑ t, (v t).sign := ht
    have a := saturate (-v) (by simp [hz]) (by simpa using ht')
      (by intro t; simpa using hb t) hm hH he
    refine ⟨Or.inr a, ?_⟩
    have h : nz v = nz (-v) := by ext t; simp [nz]
    rw [h, split_card, a.1, a.2.1]
    omega

theorem support {D : ℕ} {f : Grid q (Fin D) → ℤ}
    (hp : Profile m H f) (hm : 0 < m)
    (he : (((q-1)/2 : ℕ) : ℤ) * H = ((((q-1)/2 : ℕ) : ℤ)+1) * m) :
    (2*((q-1)/2)+1) * 2^(D-1) ≤ (univ.filter fun x => f x ≠ 0).card := by
  obtain ⟨i,x,_,hl⟩ := critical_line hp hm he
  let A := (univ : Finset (Fin D)).erase i
  have e : A.card = D-1 := by simp [A, card_erase_of_mem]
  rw [← hl, ← e, ← card_powerset, ← card_product]
  apply card_le_card_of_surjOn (fun y : Grid q (Fin D) =>
    (y i, A.filter fun j => y j ≠ x j))
  rintro ⟨t,s⟩ hs
  obtain ⟨ht,hs'⟩ := mem_product.mp hs
  have hsub : s ⊆ A := mem_powerset.mp hs'
  have hn : i ∉ s := fun h => (notMem_erase _ _) (hsub h)
  have ht' : f (Function.update x i t) ≠ 0 := (mem_filter.mp ht).2
  obtain ⟨y,hy,hc⟩ := hp.1.change_set ht' s
  refine ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩, Prod.ext ?_ ?_⟩
  · have hyi : y i = Function.update x i t i := by
      by_contra h
      exact hn ((hc i).mp h)
    simpa using hyi
  · change A.filter (fun j => y j ≠ x j) = s
    ext j
    by_cases hj : j ∈ A
    · have hji : j ≠ i := (mem_erase.mp hj).1
      simp only [mem_filter, hj, true_and]; simpa [hji] using hc j
    · simp [hj, show j ∉ s from fun h => hj (hsub h)]

end CriticalSupport
end GQ
#print axioms GQ.CriticalSupport.critical_line
#print axioms GQ.CriticalSupport.support
