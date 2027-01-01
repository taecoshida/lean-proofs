module

public import Mathlib.Tactic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
A counting proof of the low-degree part of the antichain upper bound.
No probabilities are needed. A maximal chain is encoded by a permutation of ranks.
-/
namespace BooleanChains
open Finset
variable {n : ℕ}
abbrev V (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (V n)
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
def B (n : ℕ) := n.choose (n/2)
def total (n : ℕ) := Fintype.card (P n)

def hits (s : V n) : Finset (P n) :=
  univ.filter fun e => ∀ i, i ∈ s ↔ (e i).val < s.card

theorem hit {s : V n} {e : P n} : e ∈ hits s ↔ ∀ i, i ∈ s ↔ (e i).val < s.card := by
  simp [hits]

theorem nested {s t : V n} {e : P n} (h : e ∈ hits s) (g : e ∈ hits t)
    (le : s.card ≤ t.card) : s ⊆ t :=
  fun i hi => (hit.mp g i).mpr (lt_of_lt_of_le ((hit.mp h i).mp hi) le)

theorem uniform {s t : V n} (h : s.card = t.card) : (hits t).card ≤ (hits s).card := by
  obtain ⟨σ, hs⟩ := Equiv.Perm.exists_map_finset_eq s t h
  apply card_le_card_of_injOn (fun e : P n => σ.trans e)
  · intro e he
    apply hit.mpr
    intro i
    change i ∈ s ↔ (e (σ i)).val < s.card
    rw [h, ← hit.mp he (σ i), ← hs]
    simp
  · intro a _ b _ hab
    apply Equiv.ext; intro i
    simpa using DFunLike.congr_fun hab (σ.symm i)

theorem cover (s : V n) (hs : s.card < n) :
    total n ≤ B n * (hits s).card := by
  let levels := powersetCard s.card (univ : V n)
  have all : (univ : Finset (P n)) ⊆ levels.biUnion hits := by
    intro e _
    let r : Fin n := ⟨s.card,hs⟩
    let t := (Iio r).map e.symm.toEmbedding
    have ht : t.card = s.card := by simp [t,Fin.card_Iio,r]
    refine mem_biUnion.mpr ⟨t,mem_powersetCard.mpr ⟨subset_univ _,ht⟩,hit.mpr ?_⟩
    intro i
    rw [ht]
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      have hj' : j < r := mem_Iio.mp hj
      simpa using (show j.val < s.card from hj')
    · intro hi
      exact mem_map.mpr ⟨e i,mem_Iio.mpr hi,e.symm_apply_apply _⟩
  calc
    total n = (univ : Finset (P n)).card := by simp [total]
    _ ≤ (levels.biUnion hits).card := card_le_card all
    _ ≤ ∑ t ∈ levels, (hits t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ levels, (hits s).card := sum_le_sum fun t ht =>
      uniform (mem_powersetCard.mp ht).2.symm
    _ = (n.choose s.card) * (hits s).card := by simp [levels,card_powersetCard]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_middle _ _)

/-- Swap an index i in a moving set R with a fixed b. The swap preserves
the cut s, and the cut t detects which index moved. -/
theorem swap_bound (s t R : V n) (b : Fin n)
    (hs : ∀ i ∈ R, i ∈ s ↔ b ∈ s) (ht : ∀ i ∈ R, i ∈ t ↔ b ∉ t) :
    R.card * (hits s ∩ hits t).card ≤ (hits s).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x : Fin n × P n => (Equiv.swap x.1 b).trans x.2)
  · rintro ⟨i,e⟩ h
    obtain ⟨hi,he⟩ := mem_product.mp h
    have he' := (mem_inter.mp he).1
    apply hit.mpr
    intro j
    change j ∈ s ↔ (e (Equiv.swap i b j)).val < s.card
    rw [← hit.mp he', Equiv.swap_apply_def]
    have h' := hs i hi
    split_ifs <;> grind
  · rintro ⟨i,e⟩ h ⟨j,f⟩ g eq
    obtain ⟨hi,he⟩ := mem_product.mp h
    obtain ⟨hj,hf⟩ := mem_product.mp g
    have h₁ := (mem_inter.mp he).2
    have h₂ := (mem_inter.mp hf).2
    change (Equiv.swap i b).trans e = (Equiv.swap j b).trans f at eq
    have hij : i = j := by
      by_contra hne
      have htb := ht i hi
      have hib : i ≠ b := by intro h'; subst i; tauto
      have a := DFunLike.congr_fun eq i
      simp only [Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hne hib] at a
      have b₁ := hit.mp h₁ b
      have b₂ := hit.mp h₂ i
      rw [a] at b₁
      tauto
    subst j
    have hef : e = f := by
      apply Equiv.ext; intro a
      simpa using DFunLike.congr_fun eq (Equiv.swap i b a)
    subst f
    rfl

theorem pair_bound {s t : V n} (st : s ⊂ t) (ht : t.card < n) :
    n * (hits s ∩ hits t).card ≤ 2 * ((hits s).card + (hits t).card) := by
  obtain ⟨b,hb,hb'⟩ := exists_of_ssubset st
  have hne : t ≠ univ := by intro h; simp [h] at ht
  obtain ⟨c,_,hc⟩ := exists_of_ssubset (show t ⊂ univ from ssubset_univ_iff.mpr hne)
  have h₁ := swap_bound t s s b (fun i hi => iff_of_true (st.1 hi) hb)
    (fun i hi => iff_of_true hi hb')
  rw [inter_comm] at h₁
  have h₂ := swap_bound s t (t \ s) c (by
    intro i hi
    exact iff_of_false (mem_sdiff.mp hi).2 (fun h => hc (st.1 h)))
    (fun i hi => iff_of_true (mem_sdiff.mp hi).1 hc)
  have h₃ := swap_bound s t (univ \ t) b (by
    intro i hi
    exact iff_of_false (fun h => (mem_sdiff.mp hi).2 (st.1 h)) hb')
    (by intro i hi; exact iff_of_false (mem_sdiff.mp hi).2 (not_not.mpr hb))
  have e : n = s.card + (t \ s).card + ((univ : V n) \ t).card := by
    rw [card_sdiff_of_subset st.1, card_sdiff_of_subset (subset_univ t),card_univ,Fintype.card_fin]
    have := card_le_card st.1
    omega
  conv_lhs => lhs; rw [e]
  rw [add_mul, add_mul]
  omega
end BooleanChains
#print axioms BooleanChains.cover
#print axioms BooleanChains.pair_bound
