module
public import RawColumns
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim
variable {V T A : Type} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T] [AddCommGroup A]

structure Potential (V A : Type) [AddCommGroup A] (o : V) where
  val : V → V → A
  flip : ∀ i j, val i j = - val j i
  diag : ∀ i, val i i = 0
  ground : ∀ i, val o i = 0

variable {o : V} (f : Potential V A o)
def eval (w : Face V) := f.val w.1 w.2.1 + f.val w.2.1 w.2.2 - f.val w.1 w.2.2

omit [Fintype V] [DecidableEq V] in
theorem eval_root (a b : V) : eval f (o,a,b) = f.val a b := by simp [eval,f.ground]

def potential (o : V) (L : Z V →ₗ[ℤ] A) : Potential V A o where
  val a b := L (cycle o a b)
  flip a b := by rw [swap o a b,map_neg]
  diag a := by rw [rot,collapse,map_zero]
  ground i := by rw [collapse,map_zero]

theorem evaluate (o : V) (L : Z V →ₗ[ℤ] A) (t : Face V) :
    eval (potential o L) t = L (vec t) := by
  obtain ⟨a,b,c⟩ := t
  change L (cycle o a b) + L (cycle o b c) - L (cycle o a c) = L (cycle a b c)
  rw [← map_add,← map_sub]
  congr 1
  apply Subtype.ext
  simp only [Submodule.coe_sub,Submodule.coe_add,cycle]
  rw [rev b o,rev c a]
  abel

section
variable {U : Type} [Fintype U] [LinearOrder U]

theorem solve (o : U) (w : T → Face U) (eq : T ≃ Star.Chord o)
    (h : ∀ (H : Type) [AddCommGroup H] (g : Potential U H o),
      (∀ t, eval g (w t) = 0) → ∀ x y, g.val x y = 0) :
    Function.Bijective (matrix w) := by
  let N := LinearMap.range (matrix w)
  have hz := h _ (potential o N.mkQ) (fun t => by
    rw [evaluate,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨unit t,one_col w t⟩)
  have hs : Function.Surjective (matrix w) := by
    intro z
    change z ∈ N
    have expand : z = ∑ p, Star.project o z p • Star.liftOne o p := by
      apply Star.inj o
      funext p
      simp [map_sum,Star.single]
    rw [expand]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
      ((Submodule.Quotient.mk_eq_zero N).mp (hz p.val.1 p.val.2))
  let e := Pivot.reindex o eq
  have hin := Module.End.injective_of_surjective ℤ (T → ℤ)
    (f:=e.toLinearMap.comp (matrix w)) (e.surjective.comp hs)
  exact ⟨fun _ _ he => hin (congrArg e he),hs⟩
end

/-- A closing triangle whose deleted version is replaced by a unit input.
The probes below are dual to the list and digit rows. -/
structure Seal (w : T → Face V) (m : ℕ) where
  cut : T → Face V
  lock : T
  same : ∀ u, u ≠ lock → w u = cut u
  bij : Function.Bijective (matrix cut)
  gain : ∀ (L : Z V →ₗ[ℤ] ℤ), (∀ i, L (vec (cut i)) = unit lock i) → L (vec (w lock)) = m
  read : ∀ v : V, ∃ t : T, v ∈ vertices (w t) ∧
    (t = lock ∨ (t ≠ lock ∧ ∀ (L : Z V →ₗ[ℤ] ℤ),
      (∀ i, L (vec (cut i)) = unit t i) → L (vec (w lock)) = 1 ∨ L (vec (w lock)) = -1))

namespace Seal
variable {w : T → Face V} {m : ℕ} (D : Seal w m)
def basis := LinearEquiv.ofBijective (matrix D.cut) D.bij
def row (t : T) := (LinearMap.proj t).comp D.basis.symm.toLinearMap

theorem test (t i : T) : D.row t (vec (D.cut i)) = unit t i := by
  rw [← one_col]
  change D.basis.symm (D.basis (unit i)) t = _
  rw [LinearEquiv.symm_apply_apply]
  simp [unit,eq_comm]

def delta := D.basis.symm (vec (w D.lock)) - unit D.lock

theorem update (x : T → ℤ) : D.basis.symm (matrix w x) = x + x D.lock • D.delta := by
  have e : matrix w x - matrix D.cut x =
      x D.lock • (vec (w D.lock) - vec (D.cut D.lock)) := by
    simp only [matrix,LinearMap.coe_mk,AddHom.coe_mk,← sum_sub_distrib]
    rw [sum_eq_single_of_mem D.lock (mem_univ _)]
    · rw [smul_sub]
    intro i _ hi
    rw [D.same i hi,sub_self]
  rw [← one_col D.cut,smul_sub] at e
  rw [sub_eq_iff_eq_add.mp e,map_add,map_sub,map_smul,map_smul]
  change _ - x D.lock • D.basis.symm (D.basis _) + D.basis.symm (D.basis _) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,delta,smul_sub]
  abel

theorem at_lock (x : T → ℤ) :
    D.basis.symm (matrix w x) D.lock = (m : ℤ) * x D.lock := by
  have he : D.basis.symm (vec (w D.lock)) D.lock = m :=
    D.gain (D.row _) (D.test _)
  rw [D.update,delta]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,he,unit,ite_true]
  ring

include D in
theorem independent (hm : 0 < m) : Function.Injective (matrix w) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he := D.at_lock x
  rw [hx,map_zero,Pi.zero_apply] at he
  have h₀ := (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hm.ne')
  have H := D.update x
  rw [hx,map_zero,h₀,zero_smul,add_zero] at H
  exact H.symm

def close (hm : 0 < m) : Cut (realizeRaw w (D.independent hm)) (fun _ : Unit => m) where
  E := D.basis
  l := LinearMap.pi fun _ => LinearMap.proj D.lock
  right y := ⟨fun _ => y (),by funext i; rfl⟩
  c := (LinearMap.proj ()).smulRight D.delta
  change x := by rw [realized]; exact D.update x
  gain a i := by
    have he : D.basis.symm (vec (w D.lock)) D.lock = m :=
      D.gain (D.row _) (D.test _)
    change a () + (a () • D.delta) D.lock = (m:ℤ) * a ()
    simp only [delta,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,he,unit,ite_true]
    ring

theorem readable (hm : 0 < m) : (D.close hm).Readable := by
  intro v r _ x y h inc i
  change r ∣ x D.lock
  obtain ⟨t,ht,ht'⟩ := D.read v
  rcases ht' with rfl'|⟨hne,hs⟩
  · rw [← rfl']; exact inc _ ht
  have hr : r ∣ D.basis.symm (matrix w x) t := by
    rw [realized] at h
    rw [h,map_smul]
    exact ⟨_,rfl⟩
  rw [D.update,Pi.add_apply] at hr
  have hb := dvd_sub hr (inc t ht)
  rw [add_sub_cancel_left,Pi.smul_apply,smul_eq_mul,delta,Pi.sub_apply,
    show unit D.lock t = 0 from ite_eq_right (Ne.symm hne),sub_zero] at hb
  have he : D.basis.symm (vec (w D.lock)) t = 1 ∨ D.basis.symm (vec (w D.lock)) t = -1 :=
    hs (D.row t) (D.test _)
  rcases he with h|h <;> simpa [h] using hb

end Seal
end OB.Rim
end
#print axioms OB.Rim.solve
#print axioms OB.Rim.Seal.readable
