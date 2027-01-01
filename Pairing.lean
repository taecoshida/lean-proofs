module
public import Colors
@[expose] public section

/-! Local conditional variance and the final energy pairing.
A quadratic inequality avoids dividing by the variance. -/
open Finset
namespace Ordered
noncomputable section
variable {n : ℕ} {B U : Type} [Fintype B] [Fintype U] (p : Fin n → Prob B) (q : Prob U)

def localVar (i : Fin n) (f : Obs n B U) :=
  avg p i ((f-avg p i f)*(f-avg p i f))

def energy (a : Fin n → Obs n B U) (f : Obs n B U) :=
  ∑ i, E p q (a i * localVar p i f)

theorem diagonal (f : Obs n B U) (i : Fin n) {a : Obs n B U} (ha : blind i a) :
    E p q (center p q f * (a * diff p f i)) =
      E p q ((a * (f-avg p i f)) * diff p f i) := by
  have hh : blind i (fun _ : State n B U => E p q f) := fun _ _ => rfl
  have hz := zero_pair p q f i (ha.mul ((hidden p i f).sub hh))
  rw [show center p q f * (a * diff p f i) = (a * (f-avg p i f)) * diff p f i +
    (a * (avg p i f - fun _ => E p q f)) * diff p f i by unfold center; ring,map_add,hz,add_zero]

theorem paired (f : Obs n B U) (i : Fin n) {a : Obs n B U} (ha : blind i a)
    (hb : bit a) (t : ℝ) :
    (2*t) * E p q (center p q f * (a * diff p f i)) ≤
    E p q (a * localVar p i f) + t^2 * E p q (diff p f i * diff p f i) := by
  rw [diagonal p q f i ha,localVar,extract p q ha]
  let g := f - avg p i f
  let h := diff p f i
  change (2*t) • E p q ((a*g)*h) ≤ E p q (a * (g*g)) + t^2 • E p q (h*h)
  rw [← map_smul,← map_smul,← map_add]
  apply mono
  intro x
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.add_apply]
  rcases hb x with he|he
  · rw [he]
    nlinarith [sq_nonneg (t*h x)]
  rw [he]
  nlinarith [sq_nonneg (g x - t*h x)]

theorem paired_sum {f : Obs n B U} (hf : plain f) {a : Fin n → Obs n B U}
    (ha : ∀ i, blind i (a i)) (hb : ∀ i, bit (a i)) (t : ℝ) :
    (2*t) * E p q (center p q f * ∑ i, a i * diff p f i) ≤
      energy p q a f + t^2 * variance p q f := by
  rw [mul_sum,map_sum,mul_sum,energy,decompose p q hf,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => paired p q f i (ha _) (hb _) t

omit [Fintype B] [Fintype U] in
theorem blind_add {i : Fin n} {f g : Obs n B U} (hf : blind i f) (hg : blind i g) :
    blind i (f+g) := fun _ _ => congrArg₂ (· + ·) (hf _ _) (hg _ _)

omit [Fintype B] [Fintype U] in
theorem blind_sum {K : Type} [Fintype K] {i : Fin n} {b : K → Obs n B U}
    (hb : ∀ k, blind i (b k)) : blind i (∑ k, b k) := by
  intro x v
  unfold Obs at *
  rw [Finset.sum_apply,Finset.sum_apply]
  exact sum_congr rfl fun k _ => hb k _ _
end
end Ordered
#print axioms Ordered.paired_sum
