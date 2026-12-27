import TernaryTheta
import GSharp
/-! Theorem 1, with maxima in ℕ and ordinary real base-two logarithms. -/
namespace GQ.Alphabet
open Rec Q4 Filter Asymptotics
noncomputable section

def threshold (q : ℕ) : ℝ := if q = 3 then 3 else rho q
def equality (q : ℕ) (m H : ℤ) := (H:ℝ) = threshold q * (m:ℝ)
def grows (q : ℕ) (A : ℤ → ℤ → Prop) :=
  (fun D : ℕ => binaryLog (binaryLog (maxHeight q A D))) =Θ[atTop] (fun D : ℕ => (D:ℝ))

theorem eq_three (m : ℤ) (_ : 0 < m) : equality 3 m (3*m) := by
  simp [equality,threshold]

theorem eq_large {q : ℕ} (hq : 4 ≤ q) : equality q = critical q := by
  funext m H
  apply propext
  have hr : 0 < (r q : ℝ) := by exact_mod_cast r_pos hq
  rw [equality,threshold,ite_eq_right (by omega),rho,div_mul_eq_mul_div,eq_div_iff hr.ne',mul_comm]
  unfold critical
  have ic : ∀ a b : ℤ, ((a:ℝ) = (b:ℝ)) ↔ a = b := fun _ _ => Int.cast_inj
  rw [← ic ((r q : ℤ)*H) (((r q : ℤ)+1)*m)]
  push_cast
  rfl

theorem theorem_one (q : ℕ) (hq : 3 ≤ q) :
    (∀ K : ℝ, 1 ≤ K → K < threshold q → ∀ D : ℕ,
      (q = 3 → maxHeight q (within K) D ≤ 2) ∧
      (4 ≤ q → maxHeight q (within K) D = 1)) ∧
    (∀ᶠ D : ℕ in atTop, Attains q (equality q) D (maxHeight q (equality q) D)) ∧
    grows q (equality q) ∧
    (∀ K : ℝ, threshold q ≤ K → grows q (within K)) := by
  by_cases h : q = 3
  · subst q
    refine ⟨fun K hK hu D => ⟨fun _ => ternary_strict K hK (by simpa [threshold] using hu) D,
      by omega⟩,?_,ternary_theta eq_three,?_⟩
    · filter_upwards [eventually_ge_atTop beginD] with D hd
      exact (ternary_at D hd eq_three).attained (by decide)
    · intro K hK
      have hh : 3 ≤ K := by simpa [threshold] using hK
      apply ternary_theta
      intro m hm
      unfold within
      push_cast
      exact mul_le_mul_of_nonneg_right hh (by exact_mod_cast hm.le)
  · have h4 : 4 ≤ q := by omega
    rw [eq_large h4,threshold,ite_eq_right h]
    refine ⟨fun K hK hu D => ⟨by omega,(fun _ => (sharp_phase h4 K).1 hK hu D)⟩,
      ?_,critical_theta h4,fun K => (sharp_phase h4 K).2⟩
    filter_upwards [eventually_ge_atTop (cost q)] with D hd
    exact (critical_attained h4 D hd).attained (by omega)
end
end GQ.Alphabet
#print axioms GQ.Alphabet.theorem_one
