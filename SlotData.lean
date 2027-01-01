module
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
@[expose] public section

/-! One slot of 2612.08098. The free generator z comes first.
Column j < r is b(j) times the basis vector j+1. The last column
has entries ∏_{h ≥ i} (a(h) / b(h)), with row indices starting at 0. -/
namespace SingleSlot
open Finset Matrix
variable {r : ℕ}
abbrev K (r : ℕ) := Fin (r+1)
abbrev Mat (r : ℕ) := Matrix (K r) (K r) ℤ

def orders (a : Fin r → ℕ) : K r → ℕ := Fin.lastCases 1 a
@[simp] theorem before (a : Fin r → ℕ) (j : Fin r) : orders a j.castSucc = a j := by
  simp [orders]
@[simp] theorem final_order (a : Fin r → ℕ) : orders a (Fin.last r) = 1 := by
  simp [orders]

structure Interlaced (a b : Fin r → ℕ) : Prop where
  pos : ∀ j, 0 < b j
  first : ∀ j, b j ∣ a j
  next : ∀ j, orders a j.succ ∣ b j

variable (a b : Fin r → ℕ)
def ratio (j : Fin r) : ℤ := ↑(a j / b j)
def w (i : K r) : ℤ := ∏ j : Fin r with i.val ≤ j.val, ratio a b j

theorem w_step (j : Fin r) : w a b j.castSucc = ratio a b j * w a b j.succ := by
  have h : (univ.filter fun i : Fin r => j.castSucc.val ≤ i.val) =
      insert j (univ.filter fun i : Fin r => j.succ.val ≤ i.val) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.val_castSucc,Fin.val_succ]
    omega
  unfold w
  rw [h,prod_insert (by simp)]
@[simp] theorem w_last : w a b (Fin.last r) = 1 := by
  have h : (univ.filter fun i : Fin r => (Fin.last r).val ≤ i.val) = ∅ := by
    ext i
    simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false,Fin.val_last]
    omega
  rw [w,h,prod_empty]

def relation : Mat r := Matrix.of fun i =>
  Fin.lastCases (w a b i) (fun j => if i = j.succ then (b j : ℤ) else 0)
@[simp] theorem special (i : K r) : relation a b i (Fin.last r) = w a b i := by
  simp [relation]
@[simp] theorem permanent (i : K r) (j : Fin r) :
    relation a b i j.castSucc = if i = j.succ then (b j : ℤ) else 0 := by
  simp [relation]

def rows : Mat r := Matrix.of fun i j =>
  (if j = i then (1:ℤ) else 0) -
    Fin.lastCases (motive:=fun _ => ℤ) 0
      (fun k => if j = k.succ then ratio a b k else 0) i

def cols : Mat r := Matrix.of fun i j =>
  Fin.lastCases (motive:=fun _ => ℤ) (if i = Fin.last r then 1 else 0)
    (fun k => (if i = k.succ then (↑(b k / orders a k.succ) : ℤ) else 0) -
      (if i = k.castSucc then 1 else 0)) j

def diag : Mat r := diagonal (fun i => (orders a i : ℤ))

theorem rows_step (N : Mat r) (i : Fin r) (j : K r) :
    (rows a b * N) i.castSucc j = N i.castSucc j - ratio a b i * N i.succ j := by
  simp [Matrix.mul_apply,rows,sub_mul,ite_mul,sum_sub_distrib]
theorem rows_last (N : Mat r) (j : K r) :
    (rows a b * N) (Fin.last r) j = N (Fin.last r) j := by
  simp [Matrix.mul_apply,rows,ite_mul]

end SingleSlot
