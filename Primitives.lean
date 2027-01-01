module
public import Sections
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
namespace Script
variable {R U W I J : Type} {m n k l : ℕ}
open Function
variable [DecidableEq R] {C : Matrix W U ℤ} {A : Set U} {B : Set W}
  {x y z : State R U}
abbrev Pure (C : Matrix W U ℤ) (x y : State R U) (n : ℕ) := Does C x y ∅ ∅ n

theorem Does.before (h : Does C x y A B m) (h' : Pure C y z n) :
    Does C x z A B (m+n) := by simpa using h.thenDo h' (by simp)

theorem Does.after (h : Pure C x y m) (h' : Does C y z A B n) :
    Does C x z A B (m+n) := by simpa using h.thenDo h' (by simp)

variable (C : Matrix W U ℤ) (x : State R U)
theorem cmd (o : Op R) (v : U → ℤ)
    (hv : ∀ i, v i = pull (fun b => x b i) o.x - pull (fun b => x b i) o.y) :
    Pure C x (update x o.dst v) 1 := by
  let t := fun j : ℕ => if j = 0 then x else update x o.dst v
  refine ⟨1,le_rfl,fun _ => o,t,fun _ => 0,fun _ => 0,fun _ => o.dst,
    by simp [t],by simp [t],by simp [timed],by simp [timed],by simp,?_,by simp⟩
  intro j hj r i
  obtain rfl : j = 0 := by omega
  by_cases e : r = o.dst <;> simp [t,Op.change,e,hv,update_of_ne]

theorem clear (r : R) : Pure C x (update x r 0) 1 :=
  cmd C x (blank r) _ (by simp [blank,pull])
theorem move (r a : R) : Pure C x (update x r (x a)) 1 :=
  cmd C x ⟨r,.inl a,.inr false,by simp⟩ _ (by simp [pull])
theorem neg (r a : R) : Pure C x (update x r (-x a)) 1 :=
  cmd C x ⟨r,.inr false,.inl a,by simp⟩ _ (by simp [pull])
theorem subtract (r a b : R) (hn : a ≠ b) : Pure C x (update x r (x a - x b)) 1 :=
  cmd C x ⟨r,.inl a,.inl b,by simp [hn]⟩ _ (by simp [pull])

def basis (i : U) : U → ℤ := fun u => if u = i then 1 else 0

theorem take (r : R) (i : U) : Does C x (update x r (basis i)) {i} ∅ 1 := by
  let t := fun j : ℕ => if j = 0 then x else update x r (basis i)
  refine ⟨1,le_rfl,fun _ => blank r,t,fun _ => 0,fun _ => 0,fun _ => r,
    by simp [t],by simp [t],by simp [timed],by simp [timed],by simp [blank],?_,by simp⟩
  intro j hj a u
  obtain rfl : j = 0 := by omega
  by_cases e : a = r <;> simp [t,Op.change,e,blank,basis,pull,update_of_ne]

theorem give (r : R) (w : W) (hw : x r = C w) : Does C x (update x r 0) ∅ {w} 1 := by
  let t := fun j : ℕ => if j = 0 then x else update x r 0
  refine ⟨1,le_rfl,fun _ => blank r,t,fun _ => 0,fun _ => 0,fun _ => r,
    by simp [t],by simp [t],by simp [timed],by simp [timed],by simp,?_,by simp [t,hw]⟩
  intro j hj a u
  obtain rfl : j = 0 := by omega
  by_cases e : a = r <;> simp [t,Op.change,e,blank,pull,update_of_ne]

theorem add (z d a b : R) (ha : a ≠ z) (hd : d ≠ z) (hz : x z = 0) :
    Pure C x (update x d (x a + x b)) 3 := by
  have h := (neg C x z b).before (subtract C _ d a z ha)
  have he := h.before (clear C _ z)
  rw [update_of_ne ha,update_self,sub_neg_eq_add,update_comm hd,update_idem,← hz,update_eq_self] at he
  exact he

end Script
end Film
end
#print axioms Film.Script.add
