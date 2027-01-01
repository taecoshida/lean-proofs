module
public import SizedConsequences
public import TransposeSign
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
variable {P U W X H : Type} [Fintype P] [DecidableEq P] [Fintype U] [Fintype W]
  [AddCommGroup X] [AddCommGroup H] {d n : ℕ}

def act (M : Matrix P P ℤ) (x : P → H) (p : P) := ∑ q, M p q • x q

omit [DecidableEq P] in
theorem compose (A B : Matrix P P ℤ) (x : P → H) :
    act A (act B x) = act (A*B) x := by
  ext p
  simp only [act,Matrix.mul_apply,smul_sum,sum_smul,smul_smul]
  rw [sum_comm]

theorem undo {A B : Matrix P P ℤ} (h : A*B = 1) (x : P → H) :
    act A (act B x) = x := by
  rw [compose,h]
  ext p
  simp [act,Matrix.one_apply,ite_smul]

def place (b : U ↪ P) (x : U → H) (p : P) := ∑ u, if b u = p then x u else 0

omit [Fintype P] in
theorem here (b : U ↪ P) (x : U → H) (u : U) : place b x (b u) = x u := by
  simp [place]

omit [Fintype P] in
theorem away (b : U ↪ P) (x : U → H) (p : P) (h : p ∉ Set.range b) :
    place b x p = 0 := by
  exact sum_eq_zero fun i _ => ite_eq_right (fun he => h ⟨i,he⟩)

theorem expand (M : Matrix P P ℤ) (b : U ↪ P) (x : U → H) (p : P) :
    act M (place b x) p = ∑ i, M p (b i) • x i := by
  simp only [act,place,smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (b i) (mem_univ _)]
  · simp
  intro a _ ha
  simp [Ne.symm ha]

structure Board (n d : ℕ) (P : Type) [Fintype P] [DecidableEq P] where
  r : P → Finset (Fin n)
  c : P → Finset (Fin n)
  rows : ∀ i, 0 < n ∧ (r i).card = d ∧ ∀ a ∈ r i, a.val ≠ 0
  cols : ∀ i, (c i).card = d+1 ∧ ∀ a ∈ c i, a.val ≠ 0
  B : Matrix P P ℤ
  inv : let M : Matrix P P ℤ := .of fun i j => boundary (cell (c i)) (r j)
        B * M = 1

namespace Board
variable (D : Board n d P)

def M : Matrix P P ℤ := .of fun i j => boundary (cell (D.c i)) (D.r j)
theorem left : D.B * D.M = 1 := D.inv
theorem right : D.M * D.B = 1 := mul_eq_one_comm.mp D.left

theorem row_inj : Function.Injective D.r := by
  intro a b h
  have e : (D.B * D.M) a a = (D.B * D.M) a b := by simp [Matrix.mul_apply,M,h]
  by_contra ne
  simp [D.left,ne] at e

theorem col_inj : Function.Injective D.c := by
  intro a b h
  have e : (D.M * D.B) a a = (D.M * D.B) b a := by simp [Matrix.mul_apply,M,h]
  by_contra ne
  simp [D.right,Ne.symm ne] at e

variable [NeZero n]
theorem main (i : P) : ⊥ ∉ D.r i ∧ (D.r i).card = d :=
  ⟨fun h => (D.rows i).2.2 ⊥ h rfl,(D.rows i).2.1⟩
theorem other (i : P) : (D.c i).card = d+1 ∧ ⊥ ∉ D.c i :=
  ⟨(D.cols i).1,fun h => (D.cols i).2 ⊥ h rfl⟩

theorem reduce (g : Finset (Fin n) → H) (hg : ∀ q, q ∉ Set.range D.r → g q = 0)
    (p : P) : facetSum g (D.c p) = act D.M (g ∘ D.r) p := by
  rw [← facetSum_eq g (D.other p).2]
  let f := fun q => boundary (cell (D.c p)) q • g q
  change ∑ q ∈ univ.filter (fun q => ⊥ ∉ q), f q = ∑ i, f (D.r i)
  rw [← sum_image (f:=f) (g:=D.r) D.row_inj.injOn]
  symm
  apply sum_subset
  · intro q h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,(D.main i).1⟩
  intro q _ h
  have he : q ∉ Set.range D.r := fun ⟨i,hi⟩ => h (mem_image.mpr ⟨i,mem_univ _,hi⟩)
  simp [f,hg _ he]
end Board
end Film
end
#print axioms Film.Board.reduce
