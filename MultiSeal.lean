module
public import FullCyclic
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim
open OB.Rows
variable {V T I : Type} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
  [Fintype I] [DecidableEq I]

structure MultiSeal (w : T → Face V) (d : I → ℕ) where
  cut : T → Face V
  lock : I ↪ T
  same : ∀ t, (∀ i, lock i ≠ t) → w t = cut t
  bij : Function.Bijective (matrix cut)
  gain : ∀ i (L : Z V →ₗ[ℤ] ℤ), (∀ t, L (vec (cut t)) = unit (lock i) t) →
    ∀ j, L (vec (w (lock j))) = if i = j then (d i : ℤ) else 0
  read : ∀ v : V, ∀ i, ∃ t : T, v ∈ vertices (w t) ∧ (∀ j, lock j ≠ t) ∧
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ (L : Z V →ₗ[ℤ] ℤ),
    (∀ u, L (vec (cut u)) = unit t u) → ∀ j, L (vec (w (lock j))) = if i = j then s else 0

namespace MultiSeal
variable {w : T → Face V} {d : I → ℕ} (D : MultiSeal w d)
def basis := LinearEquiv.ofBijective (matrix D.cut) D.bij
def row (t : T) := (LinearMap.proj t).comp D.basis.symm.toLinearMap

omit [Fintype I] in
theorem test (t i : T) : D.row t (vec (D.cut i)) = unit t i := by
  rw [← one_col]
  change D.basis.symm (D.basis (unit i)) t = _
  rw [LinearEquiv.symm_apply_apply]
  simp [unit,eq_comm]

def delta : (I → ℤ) →ₗ[ℤ] (T → ℤ) :=
  ∑ i, (LinearMap.proj i).smulRight (D.basis.symm (vec (w (D.lock i))) - unit (D.lock i))

theorem update (x : T → ℤ) :
    D.basis.symm (matrix w x) = x + D.delta (select D.lock x) := by
  have e : matrix w x - matrix D.cut x =
      ∑ i, x (D.lock i) • (vec (w (D.lock i)) - vec (D.cut (D.lock i))) := by
    let q := fun t => x t • (vec (w t) - vec (D.cut t))
    have eq : matrix w x - matrix D.cut x = ∑ t, q t := by
      simp only [matrix,LinearMap.coe_mk,AddHom.coe_mk,← sum_sub_distrib,q,smul_sub]
    rw [eq,← sum_image (f:=q) (g:=D.lock) (Function.Embedding.injective _).injOn]
    symm
    apply sum_subset (subset_univ _)
    intro t _ ht
    have hh : ∀ i, D.lock i ≠ t := by simpa using ht
    simp [q,D.same t hh]
  rw [sub_eq_iff_eq_add.mp e,map_add,map_sum,add_comm]
  change D.basis.symm (D.basis x) + _ = _
  rw [LinearEquiv.symm_apply_apply,delta,LinearMap.sum_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_sub,← one_col D.cut]
  change _ • (_ - D.basis.symm (D.basis _)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem result (t : T) (i : I) (s : ℤ) (a : I → ℤ)
    (he : ∀ j, D.row t (vec (w (D.lock j))) = if i = j then s else 0) :
    D.delta a t = a i * s - sectionMap D.lock a t := by
  have g (j) : D.basis.symm (vec (w (D.lock j))) t = if i = j then s else 0 := he j
  simp [delta,LinearMap.sum_apply,Finset.sum_apply,g,unit,sectionMap,mul_sub,
    sum_sub_distrib,mul_ite]

theorem at_lock (a : I → ℤ) (i : I) :
    a i + D.delta a (D.lock i) = (d i : ℤ) * a i := by
  rw [D.result _ i _ a (D.gain i _ (D.test _)),
    show sectionMap D.lock a (D.lock i) = a i from congrFun (split _ _) i]
  ring

include D in
theorem independent (hd : ∀ i, 0 < d i) : Function.Injective (matrix w) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have H := D.update x
  rw [hx,map_zero] at H
  have h₀ : select D.lock x = 0 := by
    funext i
    have h := D.at_lock (select D.lock x) i
    have he : (d i : ℤ) * (select D.lock x i) = 0 := h.symm.trans (congrFun H.symm _)
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (hd i).ne')
  rw [h₀,map_zero,add_zero] at H
  exact H.symm

def close (hd : ∀ i, 0 < d i) : Cut (realizeRaw w (D.independent hd)) d where
  E := D.basis
  l := select D.lock
  right y := ⟨sectionMap D.lock y,split _ _⟩
  c := D.delta
  change x := by rw [realized]; exact D.update x
  gain := D.at_lock

theorem readable (hd : ∀ i, 0 < d i) : (D.close hd).Readable := by
  intro v r _ x y h inc i
  change r ∣ x (D.lock i)
  obtain ⟨t,ht,hn,s,hs,hp⟩ := D.read v i
  have hr : r ∣ D.basis.symm (matrix w x) t := by
    rw [realized] at h
    rw [h,map_smul]
    exact ⟨_,rfl⟩
  rw [D.update,Pi.add_apply] at hr
  have hb := dvd_sub hr (inc t ht)
  rw [add_sub_cancel_left,D.result t i s _ (hp _ (D.test _))] at hb
  rcases hs with rfl|rfl <;> simpa [sectionMap,hn,select] using hb

end MultiSeal
end OB.Rim
end
#print axioms OB.Rim.MultiSeal.readable
