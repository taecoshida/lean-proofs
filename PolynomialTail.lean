module
public import OrdinaryLink
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


def weight (d j : ℕ) : ℝ := 24 * ((j:ℝ)+1)^2 * (j+2:ℝ)^2 * colors d j

theorem invert (d j : ℕ) : budget d j / 6 = 1 / weight d j := by
  have hc : (0:ℝ) < colors d j := by unfold colors; positivity
  rw [budget,weight,quota,quota,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

def multiplier (d : ℕ) := 48 * (512:ℝ)^(d+4)

theorem polynomial {j : ℕ} (d : ℕ) (hj : 64 ≤ j) (hr : j ≤ 64*r) :
    weight d j ≤ multiplier d * (r:ℝ)^(d+4) := by
  have h₁ : (j:ℝ)+1 ≤ 512*r := by exact_mod_cast (show j+1 ≤ 512*r by omega)
  have h₂ : (j:ℝ)+2 ≤ 512*r := by exact_mod_cast (show j+2 ≤ 512*r by omega)
  have h₃ : (colors d j:ℝ) ≤ 2 * (512*r:ℝ)^d := by
    norm_cast
    unfold colors
    rw [two_mul]
    gcongr <;> omega
  calc
    weight d j ≤ 24 * (512*r:ℝ)^2 * (512*r:ℝ)^2 * (2 * (512*r:ℝ)^d) := by
      unfold weight
      gcongr
    _ = multiplier d * (r:ℝ)^(d+4) := by
      unfold multiplier
      rw [mul_assoc (48:ℝ),← mul_pow,pow_add (512*r:ℝ) d 4]
      ring

theorem fit {j : ℕ} {z : ℝ} (hj : 64 ≤ j) (hr : j ≤ 64*r) (hz : 0 ≤ z)
    (h : multiplier d * (r:ℝ)^(d+4) * z ≤ 1) : z ≤ budget d j / 6 := by
  rw [invert,le_div_iff₀ (by unfold weight colors; positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (polynomial d hj hr) hz).trans h

#print axioms polynomial
#print axioms fit
end
end Links
