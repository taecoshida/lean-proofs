module
public import SpokeChain
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Short
open OB.Sites
variable {k h m : ℕ} (hk : 4 ≤ k+1)

theorem expansion {n : ℕ} (u : ℕ) (hu : u < 2^n) (z : ℤ) :
    (∑ i : Fin n, if u.testBit i.val then (2:ℤ)^i.val * z else 0) = (u:ℤ)*z := by
  induction n generalizing u z with
  | zero =>
    rw [pow_zero] at hu
    simp [show u = 0 by omega]
  | succ n ih =>
    rw [pow_succ] at hu
    rw [Fin.sum_univ_succ]
    have he (i : Fin n) : (2:ℤ)^(i.val+1) * z = 2^i.val * (2*z) := by
      rw [pow_succ,mul_assoc]
    simp only [he,Fin.val_succ,Nat.testBit_succ,Fin.val_zero,Nat.testBit_zero,pow_zero,one_mul]
    rw [ih (u/2) (by omega)]
    have hu' : (u:ℤ) = (u%2:ℕ) + 2*((u/2:ℕ):ℤ) := by omega
    by_cases hh : u%2=1
    · simp only [hh,decide_true,ite_true]
      conv_rhs => rw [hu',hh]
      push_cast;ring
    simp only [decide_eq_true_eq,ite_eq_right hh,zero_add]
    conv_rhs => rw [hu',show u%2=0 by omega]
    push_cast;ring

def errors (w : F k h → ℤ) :=
  (∑ i, w (digit i 8)) - (∑ i, w (digit i 5)) - flux w

def permitted (w : F k h → ℤ) :=
  (∀ i j, w (bridge i j) = 0) ∧ (∀ i j, j ≠ 5 → j ≠ 8 → w (digit i j) = 0)

variable (f : Potential (V k h) ℤ O)

theorem compute (hm : m < 2^(k+1)) (hs : (net hk).sparse f)
    (w : F k h → ℤ) (hw : permitted w)
    (he : ∀ i, eval f (forms hk (bits m) true i) = w i) :
    eval f (forms hk (bits m) false lock) = (m:ℤ) * w lock + errors w := by
  have value_eq (i : D k) : value f i = 2^i.val * w lock := by
    induction i using Fin.induction with
    | zero =>
      have hh : value f 0 = w lock := (eval_root f _ _).symm.trans (he lock)
      simp [hh]
    | succ i ih =>
      have hg (j) : eval f (twice hk i j) = 0 :=
        (he (bridge i j)).trans (hw.1 _ _)
      rw [(doubling hk f hs i hg).1,ih,Fin.val_succ,Fin.val_castSucc,pow_succ]
      ring
  have cell_eq (i : D k) : f.val (C i) (Zt i) =
      (if m.testBit i.val then (2:ℤ)^i.val * w lock else 0) +
      w (digit i 8) - w (digit i 5) := by
    have hb (j) : eval f (cell (bits m i) i j) = w (digit i j) := he (digit i j)
    rw [numeric_cell f i (bits m i) (fun j h₁ h₂ => (hb j).trans (hw.2 i j h₁ h₂)),
      value_eq,hb,hb]
    rfl
  have H := rim_sum hk (bits m) f hs
  rw [show (fun i => eval f (forms hk (bits m) true i)) = w from funext he] at H
  simp only [cell_eq,sum_sub_distrib,sum_add_distrib] at H
  rw [expansion m hm] at H
  unfold errors
  omega

def witness (t : F k h) :=
  t ≠ lock ∧ permitted (unit t) ∧ (errors (unit t) = 1 ∨ errors (unit t) = -1)

theorem private_ab (i : D k) : witness (digit (h:=h) i 5) := by
  simp [witness,permitted,errors,flux,unit,digit,read,move,link,extra,lock,bridge]
  grind

theorem private_root (i : D k) : witness (digit (h:=h) i 8) := by
  simp [witness,permitted,errors,flux,unit,digit,read,move,link,extra,lock,bridge]
  grind

theorem public_c (i : D k) : witness (read (h:=h) i) := by
  simp [witness,permitted,errors,flux,unit,digit,read,move,link,extra,lock,bridge]

theorem public_d (i : D k) : witness (move (h:=h) i) := by
  simp [witness,permitted,errors,flux,unit,digit,read,move,link,extra,lock,bridge]

theorem padding (i : Fin h) : witness (extra (k:=k) i) := by
  simp [witness,permitted,errors,flux,unit,digit,read,move,link,extra,lock,bridge]

theorem main_row : permitted (unit (lock : F k h)) ∧ errors (unit (lock : F k h)) = 0 := by
  simp [permitted,errors,flux,unit,digit,read,move,link,extra,lock,bridge]

end OB.Rim.Short
end
#print axioms OB.Rim.Short.compute
