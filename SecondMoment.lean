module
public import Survival
public import CollisionBound
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {w : E → ℝ} {b : ℕ} {δ t : ℝ}

section
variable {Ω : Type} (L : (Ω → ℝ) →ₗ[ℝ] ℝ)
theorem lin_sum {J : Type} (s : Finset J) (f : J → Ω → ℝ) :
    L (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, L (f i) := by
  rw [← map_sum]
  congr 1
  ext x
  simp

theorem lin_mul (c : ℝ) (f : Ω → ℝ) : L (fun x => c * f x) = c * L f := map_smul L c f
theorem lin_add (f g : Ω → ℝ) : L (fun x => f x + g x) = L f + L g := map_add L f g
theorem lin_sub (f g : Ω → ℝ) : L (fun x => f x - g x) = L f - L g := map_sub L f g
end

variable [Fintype V]
def remain (A : E → Finset V) (w : E → ℝ) (v : V) (x : State V E) :=
  ∑ i ∈ star A v, w i * live A (A i) x

namespace Packing
variable (h : Packing A w b δ) (ht : 0 ≤ t)
include h ht

theorem first (v : V) : load A w v * exp (-(t*b)) ≤ avg A w t (remain A w v) := by
  unfold remain load
  rw [sum_mul,lin_sum]
  exact sum_le_sum (fun i _ => by
    rw [lin_mul]
    exact mul_le_mul_of_nonneg_left (h.survives ht i) (h.nonneg i))

theorem row {v : V} {i : E} (hi : v ∈ A i) :
    avg A w t (fun x => live A (A i) x * remain A w v x) ≤
      load A w v * exp (-(t*(2*b-1))) + t * ((b:ℝ)+4*b^2)*δ := by
  have he (x : State V E) :
      live A (A i) x * remain A w v x =
      ∑ j ∈ star A v, w j * (live A (A i) x * live A (A j) x) := by
    simp only [remain,mul_sum,mul_left_comm]
  simp_rw [he]
  rw [lin_sum]
  calc
    _ ≤ ∑ j ∈ star A v, w j * (exp (-(t*(2*b-1))) +
        t * (((A i ∩ A j).card:ℝ)-1+4*b^2*δ)) := by
      apply sum_le_sum
      intro j hj
      rw [lin_mul]
      exact mul_le_mul_of_nonneg_left (h.joint ht i j _ hi (star_mem.mp hj)) (h.nonneg j)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (h.weighted hi) ht
      simp only [mul_add,mul_sum] at hh ⊢
      unfold load
      simp only [sum_mul,sum_add_distrib,mul_left_comm] at hh ⊢
      linarith

theorem second (v : V) :
    avg A w t (fun x => (remain A w v x)^2) ≤
      load A w v ^ 2 * exp (-(t*(2*b-1))) + t * ((b:ℝ)+4*b^2)*δ := by
  have he (x : State V E) : remain A w v x ^2 =
      ∑ i ∈ star A v, w i * (live A (A i) x * remain A w v x) := by
    rw [pow_two]
    conv_lhs => lhs; unfold remain
    simp only [sum_mul,mul_assoc]
  simp_rw [he]
  rw [lin_sum]
  let C := t * ((b:ℝ)+4*b^2)*δ
  calc
    _ ≤ ∑ i ∈ star A v, w i * (load A w v * exp (-(t*(2*b-1))) + C) := by
      apply sum_le_sum
      intro i hi
      rw [lin_mul]
      exact mul_le_mul_of_nonneg_left (h.row ht (star_mem.mp hi)) (h.nonneg i)
    _ ≤ _ := by
      rw [← sum_mul]
      have hδ := h.pos
      have hh := mul_le_mul_of_nonneg_right (h.capacity v) (show 0 ≤ C by unfold C; positivity)
      change load A w v * _ ≤ _ + C
      linarith

end Packing
#print axioms Packing.second
end
end Nibble
