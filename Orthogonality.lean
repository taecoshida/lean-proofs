module
public import Averaging
@[expose] public section

/-! Orthogonality of the martingale differences. Multipliers may see
the auxiliary variable and earlier sites, subject to the same-color exclusion. -/
open Finset
namespace Ordered
noncomputable section
variable {n : ℕ} {B U : Type} [Fintype B] [Fintype U] (p : Fin n → Prob B) (q : Prob U)

def variance (f : Obs n B U) := E p q (center p q f * center p q f)

theorem zero_pair (f : Obs n B U) (i : Fin n) {g : Obs n B U} (h : blind i g) :
    E p q (g * diff p f i) = 0 := by
  rw [← extract p q h,centered,mul_zero,map_zero]

theorem orthogonal (s : Finset (Fin n)) (u : Fin n → Obs n B U)
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → E p q (u i * u j) = 0) :
    E p q ((∑ i ∈ s, u i)*(∑ i ∈ s, u i)) = ∑ i ∈ s, E p q (u i * u i) := by
  rw [sum_mul,map_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum,map_sum,sum_eq_single_of_mem i hi]
  intro j hj hji
  rcases lt_or_gt_of_ne hji with hl|hl
  · rw [mul_comm]; exact h j hj i hi hl
  exact h i hi j hj hl

theorem decompose {f : Obs n B U} (h : plain f) :
    variance p q f = ∑ i, E p q (diff p f i * diff p f i) := by
  rw [variance,← telescope p q h]
  apply orthogonal
  intro i _ j _ hij
  rw [mul_comm]
  exact zero_pair p q _ _ (earlier p f hij)

theorem same_color (f : Obs n B U) (b : Fin n → Obs n B U)
    (s : Finset (Fin n)) (h : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → blind i (b j)) :
    let v := ∑ i ∈ s, b i * diff p f i
    E p q (v*v) = ∑ i ∈ s, E p q ((b i*diff p f i)*(b i*diff p f i)) := by
  apply orthogonal
  intro i hi j hj hij
  have he := zero_pair p q f i ((h i hi i hi le_rfl).mul ((h i hi j hj hij.le).mul
    (earlier p f hij)))
  rw [show b i * diff p f i * (b j * diff p f j) =
    b i * (b j * diff p f j) * diff p f i by ring,he]

def bit (a : Obs n B U) := ∀ x, a x = 0 ∨ a x = 1

theorem failure {f : Obs n B U} (hf : plain f) (i : Fin n) {b : Obs n B U}
    (hb : bit b) (ho : ∀ j, i ≤ j → blind j b) {ε : ℝ} (he : E p q b ≤ ε) :
    E p q ((b * diff p f i)*(b * diff p f i)) ≤ ε * E p q (diff p f i * diff p f i) := by
  have hid : b*b = b := by
    funext x
    rw [Pi.mul_apply]
    rcases hb x with h|h <;> simp [h]
  rw [mul_mul_mul_comm,hid,
    factor p q ((diff_plain p hf i).mul (diff_plain p hf i)) ho
      (fun j hj => (earlier p f hj).mul (earlier p f hj))]
  exact mul_le_mul_of_nonneg_right he (square p q _)

theorem cauchy (f g : Obs n B U) :
    E p q (f*g)^2 ≤ E p q (f*f) * E p q (g*g) := by
  let u := fun (x : State n B U) => Real.sqrt (mass p q x)
  let w := fun (a : Obs n B U) (x : State n B U) => u x * a x
  have eq (a b : Obs n B U) : ∑ x, w a x * w b x = E p q (a*b) := by
    rw [E_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [Pi.mul_apply]
    dsimp [w,u]
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (mass_pos p q x)]
  have h := sum_mul_sq_le_sq_mul_sq univ (w f) (w g)
  simp only [sq,eq] at h ⊢
  exact h
end
end Ordered
#print axioms Ordered.decompose
#print axioms Ordered.same_color
#print axioms Ordered.failure
#print axioms Ordered.cauchy
