import LinearLift

/-! Scale by the excess of the constant valuation over the sum
of the pairwise valuations at the selected center. -/
open Finset
namespace PteEleven.Lifting
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

theorem units (x : ℤ) :
    ∃ u : ℤ, x = (p:ℤ)^padicValInt p x * u ∧ (x ≠ 0 → ¬ (p:ℤ) ∣ u) := by
  obtain ⟨u,hu⟩ := padicValInt_dvd (p:=p) x
  refine ⟨u,hu,?_⟩
  rintro hx ⟨t,ht⟩
  have h : (p:ℤ)^(padicValInt p x + 1) ∣ x := by
    refine ⟨t,?_⟩
    rw [pow_succ,mul_assoc,← ht]
    exact hu
  exact Nat.not_succ_le_self _ (((padicValInt_dvd_iff _ _).mp h).resolve_left hx)

def valAt (p : ℕ) (a : I → ℤ) (i j : I) := padicValInt p (a i - a j)
def D (p : ℕ) (a : I → ℤ) (i : I) := ∑ j ∈ univ.erase i, valAt p a i j
def delta (p : ℕ) (a : I → ℤ) (i : I) := (univ.erase i).sup (valAt p a i)
def radius (p : ℕ) (a : I → ℤ) (c : ℤ) (i : I) := padicValInt p c - D p a i

omit hp in
theorem separated (a : I → ℤ) (c : ℤ) (i j : I)
    (h : D p a i + delta p a i < padicValInt p c) (hne : j ≠ i) :
    valAt p a i j < radius p a c i := by
  have : valAt p a i j ≤ delta p a i := le_sup (f:=valAt p a i) (mem_erase.mpr ⟨hne,mem_univ _⟩)
  unfold radius
  omega

theorem ball (a : I → ℤ) (c : ℤ) (i : I) (ha : Function.Injective a)
    (h : D p a i + delta p a i < padicValInt p c) :
    ∃ z : ℤ_[p], (∏ j, ((a i:ℤ_[p]) + (p:ℤ_[p])^radius p a c i*z - a j)) = (c:ℤ_[p]) := by
  let k := radius p a c i
  let d := valAt p a i
  let s := univ.erase i
  choose u hu hn using fun j => units (p:=p) (a i - a j)
  have hunit : ∀ j ∈ s, ¬ (p:ℤ) ∣ u j := fun j hj =>
    hn j (sub_ne_zero.mpr (ha.ne (mem_erase.mp hj).1.symm))
  obtain ⟨b,hb⟩ := padicValInt_dvd (p:=p) c
  have hl : ∀ j ∈ s, d j < k := fun j hj => separated a c i j h (mem_erase.mp hj).1
  obtain ⟨z,hz⟩ := unit_product s u (fun j => k - d j) hunit
    (fun j hj => Nat.sub_pos_of_lt (hl j hj)) b
  let g := fun j => (u j:ℤ_[p]) + (p:ℤ_[p])^(k-d j)*z
  have he (j) (hj : j ∈ s) :
      (a i:ℤ_[p]) + (p:ℤ_[p])^k*z - a j = (p:ℤ_[p])^(d j) * g j := by
    have ht : (a i:ℤ_[p]) - a j = (p:ℤ_[p])^(d j) * u j := by exact_mod_cast hu j
    unfold g
    rw [mul_add,← mul_assoc,← pow_add,Nat.add_sub_of_le (hl j hj).le,← ht]
    ring
  have hsum : k + ∑ j ∈ s, d j = padicValInt p c := by
    change padicValInt p c - D p a i + D p a i = _
    omega
  refine ⟨z,?_⟩
  change (∏ j, ((a i:ℤ_[p]) + (p:ℤ_[p])^k*z - a j)) = _
  rw [← mul_prod_erase _ _ (mem_univ i),add_sub_cancel_left,prod_congr (rfl : s = s) he,
    prod_mul_distrib,prod_pow_eq_pow_sum]
  change z * (∏ j ∈ s, g j) = (b:ℤ_[p]) at hz
  rw [mul_mul_mul_comm,← pow_add,hsum,hz]
  exact_mod_cast hb.symm
end
end PteEleven.Lifting
#print axioms PteEleven.Lifting.ball
