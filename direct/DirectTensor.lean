import GSharp
import GFullTileConcrete

/- Adapted from the MIT-licensed line-sum-palomar four-letter construction
   (Tae Coshida, 2026). Here the number of slots equals the alphabet size. -/
namespace GQ.Direct
open Q4 (Supported Primitive Magnitudes code code_separates)
open GQ.Star
variable {m : ℕ}
open Finset
open scoped BigOperators

variable {I B R : Type*}

def left (x : Grid (m+4) (Sum I B)) : Grid (m+4) I := fun i => x (.inl i)
def right (x : Grid (m+4) (Sum I B)) : Grid (m+4) B := fun b => x (.inr b)
def join (x : Grid (m+4) I) (y : Grid (m+4) B) : Grid (m+4) (Sum I B) := Sum.elim x y

@[simp] theorem left_join (x : Grid (m+4) I) (y : Grid (m+4) B) : left (join x y) = x := rfl
@[simp] theorem right_join (x : Grid (m+4) I) (y : Grid (m+4) B) : right (join x y) = y := rfl
@[simp] theorem join_left_right (x : Grid (m+4) (Sum I B)) : join (left x) (right x) = x := by
  funext j; cases j <;> rfl

variable [DecidableEq I] [DecidableEq B]

@[simp] theorem join_update_left (x : Grid (m+4) I) (y : Grid (m+4) B) (i : I) (t : Fin (m+4)) :
    join (Function.update x i t) y = Function.update (join x y) (.inl i) t := by
  funext j; cases j with
  | inl k =>
    by_cases h : k = i
    · subst k; simp [join]
    · simp [join, Function.update_of_ne h, Function.update_of_ne (show Sum.inl k ≠ Sum.inl i from fun hh => h (Sum.inl.inj hh))]
  | inr k => simp [join]

@[simp] theorem join_update_right (x : Grid (m+4) I) (y : Grid (m+4) B) (b : B) (t : Fin (m+4)) :
    join x (Function.update y b t) = Function.update (join x y) (.inr b) t := by
  funext j; cases j with
  | inl k => simp [join]
  | inr k =>
    by_cases h : k = b
    · subst k; simp [join]
    · simp [join, Function.update_of_ne h, Function.update_of_ne (show Sum.inr k ≠ Sum.inr b from fun hh => h (Sum.inr.inj hh))]

@[simp] theorem left_update_left (x : Grid (m+4) (Sum I B)) (i : I) (t : Fin (m+4)) :
    left (Function.update x (.inl i) t) = Function.update (left x) i t := by
  conv_lhs => rw [← join_left_right x]
  rw [← join_update_left, left_join]

@[simp] theorem right_update_left (x : Grid (m+4) (Sum I B)) (i : I) (t : Fin (m+4)) :
    right (Function.update x (.inl i) t) = right x := by
  conv_lhs => rw [← join_left_right x]
  rw [← join_update_left, right_join]

@[simp] theorem left_update_right (x : Grid (m+4) (Sum I B)) (b : B) (t : Fin (m+4)) :
    left (Function.update x (.inr b) t) = left x := by
  conv_lhs => rw [← join_left_right x]
  rw [← join_update_right, left_join]

@[simp] theorem right_update_right (x : Grid (m+4) (Sum I B)) (b : B) (t : Fin (m+4)) :
    right (Function.update x (.inr b) t) = Function.update (right x) b t := by
  conv_lhs => rw [← join_left_right x]
  rw [← join_update_right, right_join]

section Tensor
variable [CommRing R]
def tensor (f : Grid (m+4) I → R) (h : Grid (m+4) B → R) (x : Grid (m+4) (Sum I B)) : R :=
  f (left x) * h (right x)

omit [DecidableEq I] [DecidableEq B] in
@[simp] theorem tensor_join (f : Grid (m+4) I → R) (h : Grid (m+4) B → R) (x : Grid (m+4) I) (y : Grid (m+4) B) :
    tensor f h (join x y) = f x * h y := rfl

theorem tensor_lines {f : Grid (m+4) I → R} {h : Grid (m+4) B → R} (hf : Lines f) (hh : Lines h) :
    Lines (tensor f h) := by
  intro j x
  cases j with
  | inl i => simp only [tensor,left_update_left,right_update_left,← Finset.sum_mul, hf i (left x),zero_mul]
  | inr b => simp only [tensor,left_update_right,right_update_right,← Finset.mul_sum, hh b (right x),mul_zero]
end Tensor

theorem tensor_span (f : Grid (m+4) I → ℤ) [Fintype B] (lo hi : Grid (m+4) B)
    (he : ∀ i, lo i ≠ hi i) (g : Grid (m+4) (Sum I B) → ℚ)
    (hl : Lines g) (hs : Supported (tensor f (box lo hi)) g) :
    ∃ u : Grid (m+4) I → ℚ, Lines u ∧ Supported f u ∧ ∀ x,
      g x = u (left x) * (box lo hi (right x) : ℚ) := by
  refine ⟨fun y => g (join y lo), ?_, ?_, ?_⟩
  · intro i y
    simpa only [join_update_left] using hl (.inl i) (join y lo)
  · intro y hy
    exact hs _ (by simp [hy])
  · intro x
    have h := signed_box_span lo hi he (fun y => g (join (left x) y))
      (by intro i y; simpa only [join_update_right] using hl (.inr i) (join (left x) y))
      (fun y hy => hs _ (by simp [hy])) (right x)
    simpa only [join_left_right] using h

omit [DecidableEq B] in
theorem rat_box [Fintype B] (lo hi x : Grid (m+4) B) :
    ((box lo hi x : ℤ) : ℚ) = box lo hi x := by
  simp [box,pair]
end GQ.Direct
