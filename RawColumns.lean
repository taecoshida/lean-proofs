module
public import Verify
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim
variable {V T A : Type} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T] [AddCommGroup A]

abbrev Face (V : Type) := V × V × V
abbrev Z (V : Type) [Fintype V] := cycles (univ : Finset V)

def vertices (w : Face V) := ({w.1,w.2.1,w.2.2} : Finset V)

def cycle (a b c : V) : Z V :=
  ⟨edge a b + edge b c + edge c a, by
    refine ⟨fun i j => ?_,fun i => ?_,by simp⟩
    · simp only [Pi.add_apply]
      rw [edge_flip a _ i j,edge_flip b _ i j,edge_flip c _ i j]; abel
    · simp only [Pi.add_apply,sum_add_distrib,edge_sum]; omega⟩

def vec (w : Face V) := cycle w.1 w.2.1 w.2.2

omit [Fintype V] in
theorem rev (a b : V) : edge a b = -edge b a := by
  funext i j
  simp only [edge,Pi.neg_apply]
  omega

theorem rot (a b c : V) : cycle a b c = cycle b c a := by
  apply Subtype.ext
  change edge a b + edge b c + edge c a = edge b c + edge c a + edge a b
  abel

omit [Fintype V] in
theorem reflEdge (a : V) : edge a a = 0 := by funext i j; simp [edge]

theorem swap (a b c : V) : cycle a b c = -cycle a c b := by
  apply Subtype.ext
  change edge a b + edge b c + edge c a = -(edge a c + edge c b + edge b a)
  rw [rev a b,rev b c,rev c a]
  abel

theorem collapse (a b : V) : cycle a a b = 0 := by
  apply Subtype.ext
  change edge a a + edge a b + edge b a = 0
  rw [reflEdge,rev a b]; abel

theorem size_three (w : Face V) (h : vec w ≠ 0) :
    w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2 ∧ w.2.1 ≠ w.2.2 := by
  rcases w with ⟨a,b,c⟩
  change cycle a b c ≠ 0 at h
  exact ⟨fun e => h (by change a = b at e; subst b; exact collapse _ _),fun e => h (by
    change a = c at e; subst c; rw [rot,rot,collapse]),fun e => h (by
    change b = c at e; subst c; rw [rot,collapse])⟩

theorem same_face {v w : Face V} (hv : vec v ≠ 0) (hw : vec w ≠ 0)
    (he : vertices v = vertices w) : vec v = vec w ∨ vec v = -vec w := by
  rcases v with ⟨a,b,c⟩
  rcases w with ⟨i,j,k⟩
  obtain ⟨hab,hac,hbc⟩ := size_three _ hv
  obtain ⟨hij,hik,hjk⟩ := size_three _ hw
  have ha : a ∈ vertices (i,j,k) := he ▸ (by simp [vertices] : a ∈ vertices (a,b,c))
  have hb : b ∈ vertices (i,j,k) := he ▸ (by simp [vertices] : b ∈ vertices (a,b,c))
  have hc : c ∈ vertices (i,j,k) := he ▸ (by simp [vertices] : c ∈ vertices (a,b,c))
  simp only [vertices,mem_insert,mem_singleton] at ha hb hc
  simp only at hab hac hbc hij hik hjk
  change cycle a b c = cycle i j k ∨ cycle a b c = -cycle i j k
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> try contradiction
  all_goals first | (left; rfl) | (left; apply rot) | (left; symm; apply rot) | (right; apply swap) | (right; rw [rot a b c];apply swap) | (right; rw [←rot c a b];apply swap)

def matrix (w : T → Face V) : (T → ℤ) →ₗ[ℤ] Z V where
  toFun x := ∑ i, x i • vec (w i)
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply,smul_sum,smul_smul,smul_eq_mul,
    RingHom.id_apply]

def unit (t : T) : T → ℤ := fun j => if t = j then 1 else 0

theorem one_col (w : T → Face V) (t : T) : matrix w (unit t) = vec (w t) := by
  change ∑ i, unit t i • vec (w i) = _
  simp [unit,ite_smul]

theorem nonzero {w : T → Face V} (hi : Function.Injective (matrix w)) (t : T) :
    vec (w t) ≠ 0 := by
  intro h
  rw [← one_col] at h
  have he := hi (h.trans (map_zero _).symm)
  simpa [unit] using congrFun he t

def realizeRaw (w : T → Face V) (h : Function.Injective (matrix w)) : Complex V T where
  a t := (w t).1
  b t := (w t).2.1
  c t := (w t).2.2
  size t := by
    obtain ⟨ha,hb,hc⟩ := size_three _ (nonzero h t)
    simp [ha,hb,hc]
  distinct := by
    intro i j he
    by_contra hij
    have d := same_face (nonzero h i) (nonzero h j) he
    rw [← one_col,← one_col] at d
    rcases d with d|d
    · simpa [unit,Ne.symm hij] using congrFun (h d) i
    rw [← map_neg] at d
    simpa [unit,Ne.symm hij] using congrFun (h d) i

theorem realized (w : T → Face V) (h : Function.Injective (matrix w)) :
    (realizeRaw w h).A = matrix w := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (realizeRaw w h).boundary x = (∑ i, x i • vec (w i)).val
  rw [Submodule.coe_sum]
  rfl

end OB.Rim
end
#print axioms OB.Rim.realized
