module
public import BlockWeights
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
namespace Blocks
variable {m d k : ℕ}

open Filter
def Separated (d : ℕ) (P : Finset (Level m k)) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (i.val ∩ j.val).card < d

theorem separated {P : Finset (Level m k)} (h : Matching (low d) (uniform d) P) :
    Separated d P := by
  intro i hi j hj hne
  by_contra! hle
  obtain ⟨s,hs,hd⟩ := exists_subset_card_eq hle
  have hx := subset_inter_iff.mp hs
  have hi' : (⟨s,hd⟩ : Level m d) ∈ low d i := mem_filter.mpr ⟨mem_univ _,hx.1⟩
  exact disjoint_left.mp (h.2 i hi j hj hne) hi' (mem_filter.mpr ⟨mem_univ _,hx.2⟩)

/-- Rödl's asymptotic packing theorem, in the fixed-block-size form.
    Each member of P is a k-subset of Fin m. -/
theorem rodl (hk : d ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ P : Finset (Level m k), Separated d P ∧
      (1-ε) * (m.choose d : ℝ) ≤ (k.choose d : ℝ) * P.card := by
  rcases hk.eq_or_lt with h|h
  · subst k
    apply Eventually.of_forall
    intro m
    refine ⟨univ,?_,?_⟩
    · intro i _ j _ hne
      by_contra! hn
      have hi := eq_of_subset_of_card_le (inter_subset_left (s₁:=i.val) (s₂:=j.val))
        (i.property.trans_le hn)
      have hj := eq_of_subset_of_card_le (inter_subset_right (s₁:=i.val) (s₂:=j.val))
        (j.property.trans_le hn)
      exact hne (Subtype.ext (hi.symm.trans hj))
    rw [card_univ,level_card,Nat.choose_self,Nat.cast_one,one_mul]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hp := Nat.choose_pos hk
  have hb : (0:ℝ) < k.choose d := by exact_mod_cast hp
  obtain ⟨δ,hδ,hmatch⟩ := rounding (b:=k.choose d) hp (div_pos he hb)
  obtain ⟨N,hN⟩ := exists_nat_gt ((↑(k-d) : ℝ) / δ)
  filter_upwards [eventually_ge_atTop (N+d+k)] with m hm
  have hg : k ≤ m := by omega
  have hm' : (0:ℝ) < ↑(m-d) := by exact_mod_cast (by omega : 0 < m-d)
  have hsmall : (↑(k-d) : ℝ) / ↑(m-d) ≤ δ := by
    rw [div_le_iff₀ hm',mul_comm,← div_le_iff₀ hδ]
    exact hN.le.trans (by exact_mod_cast (by omega : N ≤ m-d))
  obtain ⟨P,hP,hsize⟩ := hmatch hsmall (packing h hg)
  refine ⟨P,separated hP,?_⟩
  have hs := mul_le_mul_of_nonneg_left hsize hb.le
  rw [mul_sub,total hk hg,level_card,← mul_assoc,mul_div_cancel₀ _ hb.ne'] at hs
  linarith

#print axioms rodl
end Blocks
end
end Nibble
