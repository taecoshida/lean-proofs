module
public import Torsion
@[expose] public section

noncomputable section
namespace OB.Profile
open Finset
variable {I J : Type} [Fintype I] [Fintype J] {a b : ℕ}

/-- At a fixed total size below the threshold there cannot be two summands
whose exponents escape the observed range. -/
theorem extrapolate (e : I → ℕ) (s : ∑ i, e i = a) (lt : a < 2*b+2) (h : ℕ) (le : b ≤ h) :
    prof e h = prof e b + min (h-b) (a-prof e b) := by
  classical
  unfold prof
  by_cases big : ∃ i, b < e i
  · obtain ⟨i,hi⟩ := big
    have other (j : I) (hj : j ∈ univ.erase i) : e j ≤ b := by
      have sub : ({j,i} : Finset I) ⊆ univ := subset_univ _
      have m := sum_le_sum_of_subset (f := e) sub
      rw [sum_insert (by simp [(mem_erase.mp hj).1]),sum_singleton,s] at m
      omega
    have q (k : ℕ) (hk : b ≤ k) : (∑ j, min k (e j)) = min k (e i) + ∑ j ∈ univ.erase i, e j := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      congr 1
      exact sum_congr rfl (fun j hj => min_eq_right ((other j hj).trans hk))
    rw [q h le,q b le_rfl]
    rw [← add_sum_erase _ _ (mem_univ i)] at s
    omega
  · push Not at big
    have q (k : ℕ) (hk : b ≤ k) : (∑ j, min k (e j)) = a := by
      exact (sum_congr rfl (fun j _ => min_eq_right ((big j).trans hk))).trans s
    rw [q h le,q b le_rfl]
    omega

theorem curvature (e : I → ℕ) (k : ℕ) :
    prof e (k+1) + prof e (k+1) =
      prof e k + prof e (k+2) + Fintype.card {i // e i = k+1} := by
  have co : Fintype.card {i // e i = k+1} = ∑ i, if e i = k+1 then 1 else 0 := by
    rw [Fintype.card_subtype,sum_boole,Nat.cast_id]
  unfold prof
  rw [co,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> omega

theorem complete {e : I → ℕ} {f : J → ℕ} (pe : ∀ i, 0 < e i) (pf : ∀ j, 0 < f j)
    (eq : ∀ h, prof e h = prof f h) : Nonempty (Family e ≃+ Family f) := by
  classical
  have count (k : ℕ) : Fintype.card {i // e i = k} = Fintype.card {j // f j = k} := by
    cases k with
    | zero =>
      have he (i : I) : e i ≠ 0 := (pe i).ne'
      have hf (j : J) : f j ≠ 0 := (pf j).ne'
      simp [he,hf]
    | succ k =>
      have p := curvature e k
      simp_rw [eq] at p
      exact Nat.add_left_cancel (p.symm.trans (curvature f k))
  let τ := fun k => Fintype.equivOfCardEq (count k)
  let u : I ≃ J := (Equiv.sigmaFiberEquiv e).symm.trans
    ((Equiv.sigmaCongrRight τ).trans (Equiv.sigmaFiberEquiv f))
  have h (i : I) : f (u i) = e i := (τ (e i) ⟨i,rfl⟩).property
  let c : ∀ i, Z (e i) ≃+ Z (f (u i)) := fun i => by rw [h]
  refine ⟨{ toEquiv := u.piCongr (fun i => (c i).toEquiv)
            map_add' := ?_ }⟩
  intro x y
  funext j
  obtain ⟨i,rfl⟩ := u.surjective j
  let F : Family e ≃ Family f := u.piCongr (fun i => (c i).toEquiv)
  change F (x+y) (u i) = F x (u i) + F y (u i)
  unfold F
  simp only [Equiv.piCongr_apply_apply,Pi.add_apply]
  exact (c i).map_add _ _

theorem unique_below [DecidableEq I] [DecidableEq J] {e : I → ℕ} {f : J → ℕ}
    (pe : ∀ i, 0 < e i) (pf : ∀ j, 0 < f j) (se : ∑ i, e i = a) (sf : ∑ j, f j = a)
    (lt : a < 2*b+2)
    (same : ∀ h ≤ b, Fintype.card (K h (Family e)) = Fintype.card (K h (Family f))) :
    Nonempty (Family e ≃+ Family f) := by
  have eq (h) (le : h ≤ b) : prof e h = prof f h := by
    have s := same h le
    rw [torsion,torsion] at s
    exact (Nat.pow_right_inj (by decide : 1 < 2)).mp s
  apply complete pe pf
  intro h
  rcases le_total h b with l|l
  · exact eq _ l
  · rw [extrapolate e se lt h l,extrapolate f sf lt h l,eq b le_rfl]

theorem ambiguity (pos : 0 < b) (large : 2*b+2 ≤ a) :
    ∃ e f : Bool → ℕ, (∀ i, 0 < e i) ∧ (∀ i, 0 < f i) ∧
    (∑ i, e i) = a ∧ (∑ i, f i) = a ∧
    (∀ h ≤ b, Fintype.card (K h (Family e)) = Fintype.card (K h (Family f))) ∧
      ¬Nonempty (Family e ≃+ Family f) := by
  let e := fun i : Bool => if i then b else a-b
  let f := fun i : Bool => if i then b+1 else a-b-1
  refine ⟨e,f,?_,?_,?_,?_,?_,?_⟩
  · intro i; unfold e; split <;> omega
  · intro i; unfold f; split <;> omega
  · simp [e]; omega
  · simp [f]; omega
  · intro h hh
    rw [torsion,torsion]
    congr 1
    simp [prof,e,f]; omega
  · rintro ⟨u⟩
    have h := invariant u (b+1)
    simp [prof,e,f] at h
    omega
end OB.Profile
