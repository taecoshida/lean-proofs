module
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Finset.Powerset
@[expose] public section



noncomputable section
namespace OB
open Finset Module
open scoped BigOperators
variable {V T U : Type} [Fintype V] [DecidableEq V] [Fintype T] [Fintype U]

/-- Triangles carry arbitrary orientations. Edges are all pairs. -/
structure Complex (V T : Type) [DecidableEq V] where
  a : T → V
  b : T → V
  c : T → V
  size : ∀ t, ({a t,b t,c t} : Finset V).card = 3
  distinct : Function.Injective (fun t => ({a t,b t,c t} : Finset V))

def edge (x y : V) : V → V → ℤ :=
  fun u v => (if u = x ∧ v = y then 1 else 0) - (if u = y ∧ v = x then 1 else 0)

def cycles (S : Finset V) : Submodule ℤ (V → V → ℤ) where
  carrier := {f | (∀ u v, f u v = - f v u) ∧ (∀ u, ∑ v, f u v = 0) ∧
    ∀ u, u ∉ S → ∀ v, f u v = 0}
  zero_mem' := by
    exact ⟨fun _ _ => (neg_zero : -(0 : ℤ) = 0).symm, fun _ => Finset.sum_const_zero, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨a,b,c⟩ ⟨d,e,h⟩
    refine ⟨fun i j => ?_,fun i => ?_,fun i hi j => ?_⟩
    · change f i j + g i j = -(f j i + g j i)
      rw [a i j,d i j,neg_add]
    · simp only [Pi.add_apply, sum_add_distrib,b,e,add_zero]
    · simp [c i hi,h i hi]
  smul_mem' := by
    rintro r f ⟨a,b,c⟩
    refine ⟨fun i j => ?_,fun i => ?_,fun i hi j => ?_⟩
    · change r • f i j = -(r • f j i)
      rw [a i j,smul_neg]
    · change (∑ j, r • f i j) = 0; rw [← Finset.smul_sum, b i, smul_zero]
    · simp [c i hi]

omit [Fintype V] in
theorem edge_flip (x y i j : V) : edge x y i j = -edge x y j i := by
  simp only [edge, and_comm (a := j = x), and_comm (a := j = y)]
  rw [neg_sub]

theorem edge_sum (x y i : V) :
    ∑ j, edge x y i j = (if i = x then 1 else 0) - (if i = y then 1 else 0) := by
  simp [edge, sum_sub_distrib, ite_and, sum_ite_irrel]

namespace Complex
variable (X : Complex V T)
def tri (t : T) : Finset V := {X.a t,X.b t,X.c t}
abbrev Faces (S : Finset V) := {t : T // X.tri t ⊆ S}
def num (S : Finset V) := Fintype.card (X.Faces S)
def column (t : T) := edge (X.a t) (X.b t) + edge (X.b t) (X.c t) + edge (X.c t) (X.a t)
omit [Fintype T] in
theorem col_mem {t : T} {S : Finset V} (h : X.tri t ⊆ S) : X.column t ∈ cycles S := by
  refine ⟨fun i j => ?_,fun i => ?_,fun i hi j => ?_⟩
  · simp only [column,Pi.add_apply]
    rw [edge_flip _ _ i j, edge_flip (X.b t) _ i j, edge_flip (X.c t) _ i j]
    simp only [neg_add]
  · simp only [column, Pi.add_apply, sum_add_distrib,edge_sum]; rw [sub_add_sub_cancel, sub_add_sub_cancel, sub_self]
  · have ha : i ≠ X.a t := fun e => hi (h (by simp [tri,e]))
    have hb : i ≠ X.b t := fun e => hi (h (by simp [tri,e]))
    have hc : i ≠ X.c t := fun e => hi (h (by simp [tri,e]))
    simp [column,edge,ha,hb,hc]

def boundary (x : T → ℤ) := ∑ t, x t • X.column t
def extend (S : Finset V) (x : X.Faces S → ℤ) (t : T) :=
  if h : X.tri t ⊆ S then x ⟨t,h⟩ else 0

theorem mem_boundary (S : Finset V) (x : X.Faces S → ℤ) :
    X.boundary (X.extend S x) ∈ cycles S := by
  apply Submodule.sum_mem
  intro t _
  by_cases h : X.tri t ⊆ S
  · exact Submodule.smul_mem _ _ (X.col_mem h)
  · simp [extend,h]

def d (S : Finset V) : (X.Faces S → ℤ) →ₗ[ℤ] cycles S where
  toFun x := ⟨X.boundary (X.extend S x),X.mem_boundary S x⟩
  map_add' x y := by
    apply Subtype.ext
    change X.boundary (X.extend S (x+y)) = X.boundary (X.extend S x) + X.boundary (X.extend S y)
    unfold boundary
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : X.tri t ⊆ S
    · simp only [extend, dite_eq_left h, Pi.add_apply, add_smul]
    · simp [extend,h]
  map_smul' r x := by
    apply Subtype.ext
    change X.boundary (X.extend S (r • x)) = r • X.boundary (X.extend S x)
    unfold boundary
    rw [smul_sum]
    apply sum_congr rfl
    intro t _
    by_cases h : X.tri t ⊆ S
    · simp only [extend, dite_eq_left h, Pi.smul_apply, smul_smul, smul_eq_mul]
    · simp [extend,h]

abbrev H (S : Finset V) := (cycles S) ⧸ LinearMap.range (X.d S)
def Indep := Function.Injective X.boundary
def Tree := X.Indep ∧ Finite (X.H univ)
end Complex
def CardEq (X : Complex V T) (Y : Complex V U) (S R : Finset V) :=
  Nonempty (X.H S ≃+ Y.H R) ∧ IsEmpty {z : X.Faces S → ℤ // X.d S z = 0 ∧ z ≠ 0} ∧
    IsEmpty {z : Y.Faces R → ℤ // Y.d R z = 0 ∧ z ≠ 0}

abbrev Cards (V : Type) [Fintype V] [DecidableEq V] :=
  {S : Finset V // S.Nonempty ∧ S ≠ univ}

def Deck (X : Complex V T) (Y : Complex V U) :=
  ∃ e : Equiv.Perm (Cards V), ∀ S, S.val.card = (e S).val.card ∧ CardEq X Y S.val (e S).val
variable {J : Type}
def Realizes (n : ℕ) (G : J → Type) [∀ j, AddCommGroup (G j)] :=
  ∃ (V T : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype T)
    (X : J → Complex V T), Fintype.card V = n ∧ 3 ≤ n ∧
    (∀ j, (X j).Tree) ∧
    (∀ j, Nonempty ((X j).H univ ≃+ G j)) ∧
    (∀ j (S : Finset V), S ≠ univ → Module.IsTorsionFree ℤ ((X j).H S)) ∧
    ∀ j l, Deck (X j) (X l)
end OB
end
theorem DeckTest.common {J : Type} [Fintype J] (G : J → Type) [∀ j, AddCommGroup (G j)] [∀ j, Finite (G j)] :
    ∃ N, ∀ n ≥ N, OB.Realizes n G := by sorry
