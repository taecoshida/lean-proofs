module
public import Resampling
@[expose] public section

/-! Invariance under one-coordinate integration follows from an
involution swapping the refreshed coordinate with an independent sample. -/
open Finset
namespace Ordered
noncomputable section
variable {n : ℕ} {B U : Type} [Fintype B] [Fintype U]
  (p : Fin n → Prob B) (q : Prob U)

def mass (x : State n B U) := q.w x.2 * ∏ i, (p i).w (x.1 i)

theorem mass_pos (x : State n B U) : 0 ≤ mass p q x :=
  mul_nonneg (q.pos _) (prod_nonneg fun _ _ => Prob.pos _ _)

theorem mass_sum : ∑ x, mass p q x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [mass,← sum_mul,q.norm,one_mul]
  rw [← Fintype.prod_sum]
  simp [Prob.norm]

def E : Obs n B U →ₗ[ℝ] ℝ where
  toFun f := ∑ x, mass p q x * f x
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum,mul_left_comm]

theorem E_apply (f : Obs n B U) : E p q f = ∑ x, mass p q x * f x := rfl

theorem const (c : ℝ) : E p q (fun _ => c) = c := by
  rw [E_apply,← sum_mul,mass_sum,one_mul]

theorem mono {f g : Obs n B U} (h : ∀ x, f x ≤ g x) : E p q f ≤ E p q g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (mass_pos p q x)

theorem pos {f : Obs n B U} (h : ∀ x, 0 ≤ f x) : 0 ≤ E p q f :=
  sum_nonneg fun x _ => mul_nonneg (mass_pos p q x) (h x)

theorem square (f : Obs n B U) : 0 ≤ E p q (f*f) := pos p q fun _ => mul_self_nonneg _

def swap (i : Fin n) : Equiv.Perm (State n B U × B) :=
  let f := fun x : State n B U × B => (change x.1 i x.2,x.1.1 i)
  let h : Function.Involutive f := by
    rintro ⟨⟨s,u⟩,b⟩
    simp [f,change,Function.update_idem]
  ⟨f,f,h,h⟩

theorem swap_weight (i : Fin n) (x : State n B U) (a : B) :
    mass p q (change x i a) * (p i).w (x.1 i) = mass p q x * (p i).w a := by
  let w := fun (x : State n B U) (j : Fin n) => (p j).w (x.1 j)
  have he : ∏ j ∈ univ.erase i, w (change x i a) j = ∏ j ∈ univ.erase i, w x j := by
    apply prod_congr rfl
    intro j hj
    simp only [w,change,Function.update_of_ne (mem_erase.mp hj).1]
  change q.w x.2 * (∏ j, w (change x i a) j) * _ = q.w x.2 * (∏ j, w x j) * _
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (w x) (mem_univ i),he]
  simp only [w,change,Function.update_self]
  ring

theorem station (i : Fin n) (f : Obs n B U) : E p q (avg p i f) = E p q f := by
  let F := fun z : State n B U × B => mass p q z.1 * (p i).w z.2 * f z.1
  have h : ∑ z, F (swap i z) = ∑ z, F z := Equiv.sum_comp (swap i) F
  have eq (x : State n B U) (a : B) : F (swap i (x,a)) =
      mass p q x * ((p i).w a * f (change x i a)) := by
    change mass p q (change x i a) * (p i).w (x.1 i) * _ = _
    rw [swap_weight,mul_assoc]; rfl
  conv_lhs at h => rw [Fintype.sum_prod_type]
  conv_rhs at h => rw [Fintype.sum_prod_type]
  simp only [eq] at h
  rw [E_apply,E_apply]
  simp only [avg_apply,mul_sum]
  refine h.trans ?_
  apply sum_congr rfl
  intro x _
  simp only [F,← sum_mul,← mul_sum,(p i).norm,mul_one]

theorem extract {i : Fin n} {f : Obs n B U} (h : blind i f) (g : Obs n B U) :
    E p q (f * avg p i g) = E p q (f*g) := by rw [← pull _ h,station]
end
end Ordered
#print axioms Ordered.mass_sum
#print axioms Ordered.station
