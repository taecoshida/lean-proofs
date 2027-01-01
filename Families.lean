module

public import LowDegree
public import Mathlib.Order.Antichain
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace BooleanChains
open Finset Real
open scoped Classical
noncomputable section
variable {n : ℕ}

def ac (A : Fam n) : Finset (Fam n) :=
  A.powerset.filter fun a => IsAntichain (· ≤ ·) (a : Set (V n))

theorem ac_iff {A a : Fam n} :
    a ∈ ac A ↔ a ⊆ A ∧ IsAntichain (· ≤ ·) (a : Set (V n)) := by
  simp only [ac, mem_filter, mem_powerset]

theorem crude (A : Fam n) : (ac A).card ≤ 2^A.card := by
  rw [← card_powerset]
  exact card_le_card (filter_subset _ _)

def shrink (A : Fam n) (s : V n) := (A.erase s) \ nbr A s

theorem split_ac (A : Fam n) (s : V n) :
    (ac A).card ≤ (ac (A.erase s)).card + (ac (shrink A s)).card := by
  have h : ac A ⊆ ac (A.erase s) ∪ (ac (shrink A s)).image (insert s) := by
    intro a ha
    obtain ⟨sub, anti⟩ := ac_iff.mp ha
    by_cases hs : s ∈ a
    · apply mem_union_right
      refine mem_image.mpr ⟨a.erase s, ac_iff.mpr ⟨?_,anti.subset (by exact erase_subset _ _)⟩,
        insert_erase hs⟩
      intro t ht
      obtain ⟨hne,hm⟩ := mem_erase.mp ht
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,sub hm⟩,fun b => ?_⟩
      rcases (mem_filter.mp b).2 with h | h
      · exact anti hs hm hne.symm h.1
      · exact anti hm hs hne h.1
    · exact mem_union_left _ (ac_iff.mpr ⟨fun t ht =>
        mem_erase.mpr ⟨by intro e; subst t; contradiction,sub ht⟩,anti⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem shrink_card {A : Fam n} {s : V n} (hs : s ∈ A) :
    (shrink A s).card + (nbr A s).card + 1 = A.card := by
  have h : nbr A s ⊆ A.erase s := by
    intro t ht
    obtain ⟨hm,he⟩ := mem_filter.mp ht
    refine mem_erase.mpr ⟨?_,hm⟩
    intro eq
    subst t
    simp [edge] at he
  rw [shrink,card_sdiff_of_subset h, Nat.sub_add_cancel (card_le_card h),card_erase_add_one hs]

/-- The potential pays for both branches when many comparable sets disappear. -/
theorem branch {K δ r s d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d)
    (budget : 4 ≤ δ^3 * d^2) (hr : s = r + d) :
    exp (K + δ*s) + exp (K + δ*r) ≤ exp (K + δ*(s+1)) := by
  have e : (δ*d/2)^2 ≤ exp (δ*d) := by
    have h : 0 ≤ δ*d/2 := by positivity
    have hl : δ*d/2 ≤ exp (δ*d/2) := by linarith [add_one_le_exp (δ*d/2)]
    apply (pow_le_pow_left₀ h hl 2).trans
    rw [sq, ← exp_add, show δ*d/2+δ*d/2 = δ*d by ring]
  have cost : 1 ≤ exp (δ*d) * δ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right e hδ.le)
    linarith only [budget]
  have pay : exp (δ*d) + 1 ≤ exp (δ*d) * exp δ := by
    have h' := mul_le_mul_of_nonneg_left (add_one_le_exp δ) (exp_pos (δ*d)).le
    linarith
  rw [show K + δ*(s+1) = K + δ*s + δ by ring, exp_add (K + δ*s) δ,
      show K + δ*s = (K + δ*r) + δ*d by rw [hr]; ring, exp_add (K + δ*r) (δ*d),
      mul_assoc, ← mul_add_one]
  exact mul_le_mul_of_nonneg_left pay (exp_pos _).le

theorem containers (D : ℕ) (δ K : ℝ) (hδ : 0 < δ)
    (budget : 4 ≤ δ^3 * ((D:ℝ)+1)^2)
    (low : ∀ k : ℕ, n*k ≤ n * B n + 4*D*k → (k:ℝ) * log 2 ≤ K)
    (A : Fam n) (proper : ∀ t ∈ A, t.card < n) :
    ((ac A).card:ℝ) ≤ exp (K + δ * A.card) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∀ s ∈ A, (nbr A s).card ≤ D
    · have l := low _ (low_degree A D proper h)
      have he : ((ac A).card : ℝ) ≤ 2^A.card := by exact_mod_cast crude A
      apply he.trans
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      exact l.trans (le_add_of_nonneg_right (by positivity))
    push Not at h
    obtain ⟨s, hs, hdeg⟩ := h
    have E := erase_ssubset hs
    have F : shrink A s ⊂ A := Finset.ssubset_of_subset_of_ssubset sdiff_subset E
    have a := ih _ E (fun t ht => proper _ (E.1 ht))
    have b := ih _ F (fun t ht => proper _ (F.1 ht))
    have e : ((ac A).card:ℝ) ≤ ((ac (A.erase s)).card:ℝ) + (ac (shrink A s)).card :=
      by exact_mod_cast split_ac A s
    apply e.trans ((add_le_add a b).trans _)
    have size := shrink_card hs
    have ae := card_erase_add_one hs
    have d : (D:ℝ) + 1 ≤ (nbr A s).card := by exact_mod_cast (show D + 1 ≤ (nbr A s).card from hdeg)
    have g : (A.card:ℝ) = (A.erase s).card + (1:ℝ) := by exact_mod_cast ae.symm
    rw [g]
    refine branch (d := ((nbr A s).card:ℝ)) hδ (by positivity) (le_trans budget ?_) ?_
    · gcongr
    · exact_mod_cast (show (A.erase s).card = (shrink A s).card + (nbr A s).card by omega)

end
end BooleanChains
#print axioms BooleanChains.containers
