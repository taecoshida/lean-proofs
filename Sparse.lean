module
public import BlocksRank
@[expose] public section


/-! Sparse rank in arbitrary characteristic. We never need to cut
the matrix down to a square minor. Rational independence of the
columns is hereditary and the two fields see the same support. -/
open Finset Module Submodule RankGap
open scoped Classical
namespace Pivot
noncomputable section
variable {I J K : Type} [Field K] [Fintype I] [Fintype J]

theorem rectangular (v : I → J → K) (q : I → J → ℚ) {s : ℕ} (hs : 7 ≤ s)
    (he : ∀ i j, q i j ≠ 0 ↔ v i j ≠ 0)
    (hi : LinearIndependent ℚ (fun j i => q i j))
    (h : overlap v) (hl : light v univ s) :
    alpha s * Fintype.card J ≤ rk v univ := by
  generalize hn : Fintype.card J = n
  induction n using Nat.strong_induction_on generalizing J with
  | ind n ih =>
    by_cases hn0 : n = 0
    · simp [hn0,rk]
    obtain ⟨hall,hm⟩ := active_card v q he hi
    have hne : (cols v (active v)).Nonempty := by
      rw [hall,← card_pos,card_univ,hn]; omega
    have hc : (cols v (active v)).card ≤ (active v).card := by rw [hall,card_univ]; exact hm
    obtain ⟨U,_,hu,hr⟩ := choose_rows h hs (light_sub hl (subset_univ (active v)))
      (fun i hi => (mem_filter.mp hi).2) hne hc
    let D := (cols v U)ᶜ
    have hcard : Fintype.card ↥D + (cols v U).card = n := by
      rw [Fintype.card_coe,show D = (cols v U)ᶜ from rfl,card_compl,
        Nat.sub_add_cancel (card_le_univ _),hn]
    have hlt : Fintype.card ↥D < n := by have := hu.card_pos; omega
    have hrec := ih _ hlt (fun i (j : ↥D) => v i j.val) (fun i (j : ↥D) => q i j.val)
      (fun i j => he i j.val) (hi.comp (fun j : ↥D => j.val) Subtype.val_injective)
      (fun j k hj => h j.val k.val (fun hh => hj (Subtype.ext hh))) (fun j => hl j.val) rfl
    have hb := block_rank v U D (fun _ hj => mem_compl.mp hj)
    rw [← hcard,Nat.cast_add,mul_add,add_comm]
    exact (add_le_add hr hrec).trans hb

theorem sparse_rank (A : Matrix I J ℤ) (K : Type) [Field K] {s : ℕ} (hs : 7 ≤ s)
    (hi : LinearIndependent ℚ (A.map (Int.cast : ℤ → ℚ)).col)
    (ha : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1)
    (hl : ∀ j, (univ.filter (fun i => A i j ≠ 0)).card ≤ s)
    (ho : ∀ j k, j ≠ k → ∀ i l, A i j ≠ 0 → A i k ≠ 0 →
      A l j ≠ 0 → A l k ≠ 0 → i = l) :
    alpha s * Fintype.card J ≤ ((A.map (Int.cast : ℤ → K)).rank:ℝ) := by
  let B := A.map (Int.cast : ℤ → K)
  have hn (i : I) (j : J) : B i j ≠ 0 ↔ A i j ≠ 0 := by
    rcases ha i j with hh|hh|hh <;> simp [B,hh]
  have he (i : I) (j : J) : ((A i j : ℤ) : ℚ) ≠ 0 ↔ B i j ≠ 0 := by rw [hn]; simp
  have h : overlap B.row := fun j k hj i l a b c d => ho j k hj i l
    ((hn _ _).mp a) ((hn _ _).mp b) ((hn _ _).mp c) ((hn _ _).mp d)
  have hb : light B.row univ s := by
    intro j
    have heq : inc B.row univ j = univ.filter (fun i => A i j ≠ 0) := by
      ext i; rw [mem_inc,mem_filter]; exact and_congr_right (fun _ => hn i j)
    rw [heq]; exact hl j
  have hres := rectangular B.row (fun i j => (A i j:ℚ)) hs he hi h hb
  change _ ≤ (B.rank:ℝ)
  rw [← Matrix.finrank_span_range_row,← Set.image_univ]
  have hx : (Set.univ : Set I) = (↑(Finset.univ : Finset I) : Set I) := by ext; simp
  rw [hx]
  exact hres
end
end Pivot
#print axioms Pivot.rectangular
#check Pivot.sparse_rank
#print axioms Pivot.sparse_rank
