module
public import SecondMoment
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {w : E → ℝ} {b : ℕ} {δ t : ℝ}

variable [Fintype V]

def factor (b : ℕ) (t : ℝ) := exp (t*((b:ℝ)-1))
def raw (A : E → Finset V) (w : E → ℝ) (b : ℕ) (t : ℝ) (x : State V E) (i : E) :=
  factor b t * (w i * live A (A i) x)
def residual (A : E → Finset V) (w : E → ℝ) (b : ℕ) (t : ℝ) (v : V) (x : State V E) :=
  load A (raw A w b t x) v - load A w v * live A {v} x
def varianceFactor (b : ℕ) (t : ℝ) :=
  (factor b t)^2 * (t * ((b:ℝ) + 4*b^2))

theorem factor_pos (b : ℕ) (t : ℝ) : 0 < factor b t := exp_pos _
theorem growth (b : ℕ) (t : ℝ) : factor b t * exp (-(t*b)) = exp (-t) := by
  rw [factor,← exp_add]
  congr 1
  ring

theorem raw_load (A : E → Finset V) (w : E → ℝ) (b : ℕ) (t : ℝ) (v : V) (x : State V E) :
    load A (raw A w b t x) v = factor b t * remain A w v x := by
  simp only [load,raw,remain,mul_sum]

theorem live_id (v : V) (x : State V E) :
    remain A w v x * live A {v} x = remain A w v x := by
  rw [remain,sum_mul]
  apply sum_congr rfl
  intro i hi
  have he : A i ∪ {v} = A i := union_eq_left.mpr (singleton_subset_iff.mpr (star_mem.mp hi))
  rw [mul_assoc,← live_union,he]

theorem expand (v : V) (x : State V E) :
    residual A w b t v x ^ 2 =
    factor b t ^ 2 * (remain A w v x)^2 -
    (2 * factor b t * load A w v) * remain A w v x +
    (load A w v)^2 * live A {v} x := by
  rw [residual,raw_load,sub_sq,mul_pow,mul_pow]
  have he : live A {v} x ^2 = live A {v} x := by
    rcases clear_zero_one (events A {v}) x with h|h <;> simp [live,h]
  rw [he]
  linear_combination -2 * factor b t * load A w v * live_id (A:=A) (w:=w) v x

namespace Packing
variable (h : Packing A w b δ)
include h

theorem raw_nonneg (t : ℝ) (x : State V E) (i : E) : 0 ≤ raw A w b t x i := by
  exact mul_nonneg (factor_pos b t).le (mul_nonneg (h.nonneg i) (by
    rcases clear_zero_one (events A (A i)) x with he|he <;> simp [live,he]))

theorem raw_le (t : ℝ) (x : State V E) (i : E) : raw A w b t x i ≤ factor b t * w i := by
  have hf := factor_pos b t
  have hi := h.nonneg i
  rcases clear_zero_one (events A (A i)) x with he|he <;>
    simp [raw,live,he]; positivity

theorem raw_cap (t : ℝ) (v : V) (x : State V E) : load A (raw A w b t x) v ≤ factor b t := by
  calc
    _ ≤ ∑ i ∈ star A v, factor b t * w i := sum_le_sum (fun i _ => h.raw_le t x i)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (factor_pos b t).le (h.capacity v)

theorem variance (ht : 0 ≤ t) (v : V) :
    avg A w t (fun x => residual A w b t v x ^ 2) ≤ varianceFactor b t * δ := by
  have hf := factor_pos b t
  have hv := h.load_nonneg v
  have hl := mul_le_mul_of_nonneg_left (h.first ht v)
    (show 0 ≤ 2 * factor b t * load A w v by positivity)
  have hu := mul_le_mul_of_nonneg_left (h.second ht v) (sq_nonneg (factor b t))
  have e : factor b t ^ 2 * exp (-(t*(2*b-1))) = exp (-t) := by
    rw [factor,pow_two,← exp_add,← exp_add]
    congr 1
    ring
  simp_rw [expand]
  rw [lin_add,lin_sub,lin_mul,lin_mul,lin_mul,live_mean,single_cost,mul_one]
  unfold varianceFactor
  linear_combination hu + hl + (load A w v)^2 * e - 2 * (load A w v)^2 * growth b t
end Packing
#print axioms Packing.variance
end
end Nibble
