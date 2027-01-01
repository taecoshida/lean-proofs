module
public import PinnedSource
@[expose] public section

/-! Finite independent coordinates, with a separate finite auxiliary law.
The state space of each coordinate is arbitrary and the laws can differ. -/
open Finset
namespace Ordered
noncomputable section
structure Prob (B : Type) [Fintype B] where
  w : B → ℝ
  pos : ∀ b, 0 ≤ w b
  norm : ∑ b, w b = 1

abbrev State (n : ℕ) (B U : Type) := (Fin n → B) × U
abbrev Obs (n : ℕ) (B U : Type) := State n B U → ℝ
variable {n : ℕ} {B U : Type}

def change (x : State n B U) (i : Fin n) (b : B) : State n B U :=
  (Function.update x.1 i b,x.2)

def blind (i : Fin n) (f : Obs n B U) := ∀ x b, f (change x i b) = f x
def plain (f : Obs n B U) := ∀ y z : State n B U, y.1 = z.1 → f y = f z

theorem blind.mul {i : Fin n} {f g : Obs n B U} (h : blind i f) (k : blind i g) :
    blind i (f*g) := fun _ _ => congrArg₂ (· * ·) (h _ _) (k _ _)

theorem blind.sub {i : Fin n} {f g : Obs n B U} (h : blind i f) (k : blind i g) :
    blind i (f-g) := fun _ _ => congrArg₂ (· - ·) (h _ _) (k _ _)

theorem plain.mul {f g : Obs n B U} (h : plain f) (k : plain g) :
    plain (f*g) := fun x y e => congrArg₂ (· * ·) (h x y e) (k x y e)

theorem plain.sub {f g : Obs n B U} (h : plain f) (k : plain g) :
    plain (f-g) := fun x y e => congrArg₂ (· - ·) (h x y e) (k x y e)

variable [Fintype B] (p : Fin n → Prob B)

def avg (i : Fin n) : Obs n B U →ₗ[ℝ] Obs n B U where
  toFun f x := ∑ b, (p i).w b * f (change x i b)
  map_add' _ _ := by ext; simp [mul_add,sum_add_distrib]
  map_smul' a f := by ext; simp [mul_sum,mul_left_comm]

theorem avg_apply (i : Fin n) (f : Obs n B U) (x) :
    avg p i f x = ∑ b, (p i).w b * f (change x i b) := rfl

theorem hidden (i : Fin n) (f : Obs n B U) : blind i (avg p i f) := by
  intro x b
  simp only [avg_apply,change,Function.update_idem]

theorem fixed {i : Fin n} {f : Obs n B U} (h : blind i f) : avg p i f = f := by
  funext x
  simp only [avg_apply,h x,← sum_mul,(p i).norm,one_mul]

theorem pull {i : Fin n} {f : Obs n B U} (h : blind i f) (g : Obs n B U) :
    avg p i (f*g) = f * avg p i g := by
  funext x
  simp only [avg_apply,Pi.mul_apply,h x,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem preserve (j : Fin n) {i : Fin n} {f : Obs n B U} (h : blind i f) :
    blind i (avg p j f) := by
  by_cases he : i = j
  · subst j; exact hidden _ _ _
  intro x b
  rw [avg_apply,avg_apply]
  refine sum_congr rfl (fun a _ => ?_)
  have eq : change (change x i b) j a = change (change x j a) i b :=
    Prod.ext (Function.update_comm (β:=fun _ => B) he b a x.1) rfl
  rw [eq,h]

theorem avg_plain (j : Fin n) {f : Obs n B U} (h : plain f) : plain (avg p j f) := by
  intro x y e
  simp only [avg_apply]
  exact sum_congr rfl fun b _ => congrArg _ (h _ _ (congrArg (fun t => Function.update (β:=fun _ => B) t j b) e))

theorem commute (i j : Fin n) (f : Obs n B U) :
    avg p i (avg p j f) = avg p j (avg p i f) := by
  by_cases he : i = j
  · rw [he]
  funext x
  simp only [avg_apply,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  have eq : change (change x i b) j a = change (change x j a) i b :=
    Prod.ext (Function.update_comm (β:=fun _ => B) he b a x.1) rfl
  rw [eq,mul_left_comm]
end
end Ordered
