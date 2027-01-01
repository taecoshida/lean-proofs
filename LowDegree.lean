module

public import Chains

@[expose] public section

namespace BooleanChains
open Finset
variable {n : ℕ}

def edge (s t : V n) : Prop := s ⊂ t ∨ t ⊂ s
instance (s t : V n) : Decidable (edge s t) := by unfold edge; infer_instance

theorem edge_symm (s t : V n) : edge s t ↔ edge t s := or_comm

def nbr (A : Fam n) (s : V n) := A.filter (edge s)
def weight (s : V n) := (hits s).card
def good (A : Fam n) (s : V n) := hits s \ (nbr A s).biUnion hits

theorem good_total (A : Fam n) : (∑ s ∈ A, (good A s).card) ≤ total n := by
  have hd : (A : Set (V n)).PairwiseDisjoint (good A) := by
    intro s hs t ht hne
    apply disjoint_left.mpr
    intro e h g
    obtain ⟨se, bad⟩ := mem_sdiff.mp h
    have te := (mem_sdiff.mp g).1
    apply bad
    refine mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,?_⟩,te⟩
    rcases le_total s.card t.card with le | le
    · exact Or.inl ((nested se te le).ssubset_of_ne hne)
    · exact Or.inr ((nested te se le).ssubset_of_ne hne.symm)
  rw [← card_biUnion hd]
  exact card_le_univ _

theorem weight_row {A : Fam n} (proper : ∀ t ∈ A, t.card < n) {s : V n} (hs : s ∈ A) :
    n * weight s ≤ n * (good A s).card +
      2 * ∑ t ∈ nbr A s, (weight s + weight t) := by
  have h : hits s ⊆ good A s ∪ (nbr A s).biUnion (fun t => hits s ∩ hits t) := by
    intro e he
    by_cases bad : e ∈ (nbr A s).biUnion hits
    · obtain ⟨t, ht, et⟩ := mem_biUnion.mp bad
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨he,et⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he,bad⟩)
  have h' : weight s ≤ (good A s).card + ∑ t ∈ nbr A s, (hits s ∩ hits t).card :=
    (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  apply (Nat.mul_le_mul_left n h').trans
  rw [mul_add, mul_sum, mul_sum]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro t ht
  obtain ⟨ht', hst | hts⟩ := mem_filter.mp ht
  · exact pair_bound hst (proper _ ht')
  · rw [inter_comm, add_comm (weight s)]
    exact pair_bound hts (proper _ hs)

theorem count_weights (A : Fam n) :
    (∑ s ∈ A, ∑ t ∈ nbr A s, (weight s + weight t)) =
    2 * ∑ s ∈ A, (nbr A s).card * weight s := by
  have sym : (∑ s ∈ A, ∑ t ∈ nbr A s, weight t) =
      ∑ s ∈ A, ∑ _t ∈ nbr A s, weight s := by
    simp only [nbr, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : edge j i
    · simp [h, (edge_symm j i).mp h]
    · simp [h, mt (edge_symm i j).mp h]
  simp only [sum_add_distrib]
  rw [sym,two_mul]
  simp

theorem low_degree (A : Fam n) (D : ℕ) (proper : ∀ t ∈ A, t.card < n)
    (bound : ∀ s ∈ A, (nbr A s).card ≤ D) :
    n * A.card ≤ n * B n + 4 * D * A.card := by
  let W := ∑ s ∈ A, weight s
  have hW : n * W ≤ n * total n + 4 * D * W := by
    have h := sum_le_sum (s := A) fun _ hs => weight_row proper hs
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, count_weights] at h
    have hk : (∑ s ∈ A, (nbr A s).card * weight s) ≤ D * W := by
      unfold W
      rw [mul_sum]
      exact sum_le_sum fun s hs => Nat.mul_le_mul_right _ (bound s hs)
    apply h.trans
    apply Nat.add_le_add (Nat.mul_le_mul_left _ (good_total _))
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hk)) (by ring_nf; exact le_rfl)
  have hC : A.card * total n ≤ B n * W := by
    have c := sum_le_sum (s := A) fun s hs => cover s (proper _ hs)
    simpa only [sum_const, smul_eq_mul, ← mul_sum, W, weight] using c
  have pos : 0 < total n := Fintype.card_pos
  by_cases h : n ≤ 4*D
  · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _)
  have h' : 0 ≤ (n:ℤ) - 4*D := by omega
  have c : (A.card:ℤ) * total n ≤ (B n : ℤ) * W := by exact_mod_cast hC
  have u : (n:ℤ) * W ≤ n * (total n:ℤ) + 4 * D * (W:ℤ) := by exact_mod_cast hW
  have t : (0:ℤ) < total n := by exact_mod_cast pos
  have goal : (n:ℤ) * A.card ≤ n * (B n : ℤ) + 4 * D * (A.card:ℤ) := by
    apply le_of_mul_le_mul_right _ t
    linear_combination mul_le_mul_of_nonneg_left c h' +
      mul_le_mul_of_nonneg_left u (Int.natCast_nonneg (B n))
  exact_mod_cast goal

end BooleanChains
#print axioms BooleanChains.low_degree
