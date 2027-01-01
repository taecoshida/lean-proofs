module
public import OpenSet
@[expose] public section

open Finset Ordered
open scoped Classical
namespace Unpin
noncomputable section
variable {n k d : ℕ} {U : Type} [Fintype U] {a : Fin n → Obs n Bool U} (p : unitInterval) (q : Prob U)


open PinnedSource
variable {e : Fin n ↪ Site d}

def touches (η : Config d) (z : Site d) := ∃ y ∈ cluster η 0, z ∈ nbr y

theorem cluster_step {η : Config d} {y z : Site d} (h : y ∈ cluster η 0)
    (hn : z ∈ nbr y) (hz : η z = true) : z ∈ cluster η 0 := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1,⟨y,hk,hn⟩,hz⟩

theorem cluster_grows {η ξ : Config d} (h : ∀ z, η z = true → ξ z = true) :
    cluster η 0 ⊆ cluster ξ 0 := by
  rintro y ⟨k,hk⟩
  induction k generalizing y with
  | zero => exact ⟨0,hk.1,h _ hk.2⟩
  | succ k ih =>
    obtain ⟨⟨z,hz,hn⟩,hy⟩ := hk
    exact cluster_step (ih hz) hn (h _ hy)

theorem first_entrance {η : Config d} {z : Site d} (hz : z ≠ 0) (h : touches η z) :
    touches (Function.update η z false) z := by
  obtain ⟨y,⟨k,hk⟩,hn⟩ := h
  let ξ := Function.update η z false
  suffices h : touches ξ z ∨ y ∈ cluster ξ 0 from h.elim id fun hy => ⟨y,hy,hn⟩
  clear hn
  induction k generalizing y with
  | zero =>
    have hy : 0 = y := hk.1
    subst y
    exact Or.inr ⟨0,rfl,(Function.update_of_ne (Ne.symm hz) false η).trans hk.2⟩
  | succ k ih =>
    obtain ⟨⟨u,hu,hn⟩,hy⟩ := hk
    rcases ih u hu with h|h
    · exact Or.inl h
    by_cases he : y = z
    · subst y; exact Or.inl ⟨u,h,hn⟩
    exact Or.inr (cluster_step h hn ((Function.update_of_ne he false η).trans hy))

theorem touched_of_open {η : Config d} {z : Site d} (hz : z ≠ 0) (h : z ∈ cluster η 0) :
    touches η z := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero => exact (hz hk.1.symm).elim
  | succ k =>
    obtain ⟨⟨u,hu,hn⟩,_⟩ := hk
    exact ⟨u,⟨k,hu⟩,hn⟩

omit [Fintype U] in
theorem grant_of_touch (ho : connectedOrder e) (x : State n Bool U) {i : Fin n}
    (h : touches (pin {0} (field e x)) (e i)) : grant e i x = 1 := by
  have ha : allowed {0} (e i) (field e x) := ⟨0,by simp,first_entrance (ho.1 i) h⟩
  exact ite_eq_left ha

def linked (e : Fin n ↪ Site d) (W : Finset (Fin n)) :=
  ∀ T ⊂ W, T.Nonempty → ∃ j ∈ W, j ∉ T ∧ (e j ∈ nbr 0 ∨ ∃ u ∈ T, e j ∈ nbr (e u))

def restored (e : Fin n ↪ Site d) (k : ℕ) (x : State n Bool U) :=
  pin {0} (field e (force x k))

omit [Fintype U] in
theorem grows (e : Fin n ↪ Site d) (k : ℕ) (x : State n Bool U) (S : Finset (Fin n)) :
    cluster (restored e k x) 0 ⊆ cluster (restored e k (openedSet x S)) 0 := by
  apply cluster_grows
  intro y hy
  by_cases he : y = 0
  · simp [restored,pin,he]
  by_cases hm : ∃ i, e i = y
  · obtain ⟨i,rfl⟩ := hm
    simp [restored,pin,he,field_at,force_val,openedSet] at hy ⊢
    exact hy.imp_right Or.inr
  simp [restored,pin,he,field,hm] at hy

#print axioms first_entrance
#print axioms grant_of_touch
end
end Unpin
