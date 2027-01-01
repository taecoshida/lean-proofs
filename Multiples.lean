module
public import Primitives
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
namespace Script
variable {R U W I J : Type} {m n k l : ℕ}
open Function
variable [DecidableEq R] (C : Matrix W U ℤ) (x : State R U)

theorem multiply (z d a : R) (hd : d ≠ z) (ha : a ≠ d) (hz : x z = 0) (b : ℕ) :
    Pure C x (update x d (b • x a)) (1 + 6 * Nat.log 2 b) := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h : 2 ≤ b
    · have l : 1 ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by decide) h
      have e := ih (b/2) (by omega)
      rw [Nat.log_div_base] at e
      have e' := e.before (add C _ z d d d hd hd (by rw [update_of_ne (Ne.symm hd),hz]))
      rw [update_self,update_idem] at e'
      rcases Nat.mod_two_eq_zero_or_one b with r|r
      · rw [show b • x a = (b/2) • x a + (b/2) • x a by rw [← add_smul];congr 1;omega]
        exact e'.pad (by omega)
      have ee := e'.before (add C _ z d d a hd hd (by rw [update_of_ne (Ne.symm hd),hz]))
      rw [update_self,update_of_ne ha,update_idem] at ee
      rw [show b • x a = (b/2) • x a + (b/2) • x a + x a by
        rw [← add_smul,← succ_nsmul];congr 1;omega]
      exact ee.pad (by omega)
    have h' : b ≤ 1 := by omega
    interval_cases b
    · simpa using clear C x d
    · simpa using move C x d a

theorem bump (z t d a : R) (ht : t ≠ z) (ha : a ≠ t) (hd : d ≠ t) (he : d ≠ z)
    (hz : x z = 0) (hx : x t = 0) (b : ℕ) :
    Pure C x (update x d (x d + b • x a)) (5 + 6 * Nat.log 2 b) := by
  have h := (multiply C x z t a ht ha hz b).before
    (add C _ z d d t he he (by rw [update_of_ne (Ne.symm ht),hz]))
  have e := h.before (clear C _ t)
  rw [update_of_ne hd,update_self,update_comm hd,update_idem,← hx,update_eq_self] at e
  exact e.pad (by omega)

abbrev Reg (I : Type) := I ⊕ Fin 4
abbrev line (i : I) : Reg I := .inl i
abbrev source : Reg I := .inr 0
abbrev sumReg : Reg I := .inr 1
abbrev product : Reg I := .inr 2
abbrev minus : Reg I := .inr 3
def bank (v : I → U → ℤ) (s b : U → ℤ) : State (Reg I) U
  | .inl i => v i
  | .inr 0 => s
  | .inr 1 => b
  | .inr _ => 0

theorem empty : bank (0 : I → U → ℤ) 0 0 = 0 := by
  funext a
  rcases a with i|i
  · rfl
  fin_cases i <;> rfl

variable [DecidableEq I] (v : I → U → ℤ) (s b x : U → ℤ)
@[simp] theorem set_source : update (bank v s b) source x = bank v x b := by
  funext a
  rcases a with i|i
  · simp [source,bank]
  fin_cases i <;> simp [source,bank]
@[simp] theorem set_sum : update (bank v s b) sumReg x = bank v s x := by
  funext a
  rcases a with i|i
  · simp [sumReg,bank]
  fin_cases i <;> simp [sumReg,bank]
@[simp] theorem set_line (i : I) : update (bank v s b) (line i) x = bank (update v i x) s b := by
  funext a
  rcases a with j|j
  · by_cases e : j = i <;> simp [line,bank,e]
  fin_cases j <;> simp [line,bank]
omit [DecidableEq I] in
@[simp] theorem at_source : bank v s b source = s := rfl
omit [DecidableEq I] in
@[simp] theorem at_sum : bank v s b sumReg = b := rfl
omit [DecidableEq I] in
@[simp] theorem at_line (i : I) : bank v s b (line i) = v i := rfl

theorem accumulate (i : I) (n : ℕ) :
    Pure C (bank v s b) (bank (update v i (v i + n • s)) s b) (5 + 6 * Nat.log 2 n) := by
  simpa using bump C (bank v s b) minus product (line i) source (by simp [product,minus])
    (by simp [source,product]) (by simp [line,product]) (by simp [line,minus]) rfl rfl n

theorem gather (i : I) (n : ℕ) :
    Pure C (bank v s b) (bank v s (b + n • v i)) (5 + 6 * Nat.log 2 n) := by
  simpa using bump C (bank v s b) minus product sumReg (line i) (by simp [product,minus])
    (by simp [line,product]) (by simp [sumReg,product]) (by simp [sumReg,minus]) rfl rfl n

theorem prepare (n : ℕ) :
    Pure C (bank v s 0) (bank v s (n • s)) (1 + 6 * Nat.log 2 n) := by
  simpa using multiply C (bank v s 0) minus sumReg source (by simp [sumReg,minus])
    (by simp [source,sumReg]) rfl n

end Script
end Film
end
#print axioms Film.Script.multiply
#print axioms Film.Script.accumulate
