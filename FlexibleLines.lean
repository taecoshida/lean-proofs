module
public import RealizationV3
@[expose] public section

open Finset HomotopyTypes HomotopyTypes.Blocks
namespace Registers
noncomputable section
/-! Affine blocks with an arbitrary number of columns, using the trail
from HomotopyTypes.Blocks.Lines. -/
/-- A sequence of `(p - 1) ^ 2` blocks. -/
theorem exists_blocks {p w : ℕ} (hp : p.Prime) (hw : w ≤ p) (hp' : 3 ≤ p) {i₀ i₁ : Fin w} (hi : i₀ ≠ i₁) :
    ∃ B : ℕ → Fin w → Fin p,
      (∀ j < (p - 1) * (p - 1), ∀ j' < (p - 1) * (p - 1), ∀ x y, x ≠ y → B j x = B j' x →
        B j y = B j' y → j = j') ∧
      ∀ j, (j % 2 = 0 → B (j + 1) i₀ = B j i₀) ∧
        (j % 2 = 1 → B (j + 1) i₁ = B j i₁) := by
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨m', hm'⟩ : ∃ m', p - 1 = 2 * m' := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact ⟨(p - 1) / 2, by omega⟩
  let r : Fin w → ZMod p := fun x => (x.val : ZMod p)
  have cast_inj : ∀ a b : ℕ, a < p → b < p → (a : ZMod p) = b → a = b := by
    intro a b ha hb h
    have := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this
  have r_inj : ∀ x y, r x = r y → x = y := by
    intro x y h
    exact Fin.ext (cast_inj _ _ (x.isLt.trans_le hw) (y.isLt.trans_le hw) h)
  have hr : r i₀ - r i₁ ≠ 0 := by
    intro h
    have := r_inj _ _ (sub_eq_zero.mp h)
    exact hi this
  let f : ℕ → Fin w → ZMod p := fun j x =>
    ((clm (p - 1) j : ZMod p) * (r x - r i₁) - (row (p - 1) j : ZMod p) *
      (r x - r i₀)) / (r i₀ - r i₁)
  have f0 : ∀ j, f j i₀ = clm (p - 1) j := by
    intro j; simp only [f, sub_self, mul_zero, sub_zero]; exact mul_div_cancel_right₀ _ hr
  have f1 : ∀ j, f j i₁ = row (p - 1) j := by
    intro j
    have : f j i₁ = ((row (p - 1) j : ZMod p) * (r i₀ - r i₁)) /
        (r i₀ - r i₁) := by
      simp only [f]; congr 1; ring
    rw [this]; exact mul_div_cancel_right₀ _ hr
  have val_inj : ∀ a b : ZMod p, (⟨a.val, ZMod.val_lt a⟩ : Fin p) = ⟨b.val, ZMod.val_lt b⟩ → a = b :=
    fun a b h => ZMod.val_injective p (congrArg Fin.val h)
  refine ⟨fun j x => ⟨(f j x).val, ZMod.val_lt _⟩, ?_, ?_⟩
  · intro j hj j' hj' x y hxy h1 h2
    have h1 := val_inj _ _ h1
    have h2 := val_inj _ _ h2
    simp only [f] at h1 h2
    rw [div_left_inj₀ hr] at h1 h2
    have hne : r x - r y ≠ 0 := fun h => hxy (r_inj _ _ (sub_eq_zero.mp h))
    -- the two lines have the same slope
    have e1 : ((clm (p - 1) j : ZMod p) - clm (p - 1) j') - (row (p - 1) j - row (p - 1) j') = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_right hne
      linear_combination h1 - h2
    have e2 : (clm (p - 1) j : ZMod p) - clm (p - 1) j' = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_right hr
      linear_combination h1 - (r x - r i₀) * e1
    have e3 : (row (p - 1) j : ZMod p) - row (p - 1) j' = 0 := by linear_combination e2 - e1
    have hpos : 0 < p - 1 := by omega
    have c1 := cast_inj _ _ (by have := Nat.mod_lt (j / 2 % (p - 1) + 2 * (j / 2 / (p - 1)) + 1) hpos
                                unfold clm; omega)
      (by have := Nat.mod_lt (j' / 2 % (p - 1) + 2 * (j' / 2 / (p - 1)) + 1) hpos
          unfold clm; omega) (sub_eq_zero.mp e2)
    have c2 := cast_inj _ _ (by have := Nat.mod_lt (j / 2 % (p - 1) + j % 2) hpos
                                unfold row; omega)
      (by have := Nat.mod_lt (j' / 2 % (p - 1) + j' % 2) hpos
          unfold row; omega) (sub_eq_zero.mp e3)
    rw [hm'] at hj hj' c1 c2
    exact cell_inj hj hj' c2 c1
  · intro j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · apply Fin.ext
      change (f (j + 1) _).val = (f j _).val
      rw [f0, f0, clm_succ h]
    · apply Fin.ext
      change (f (j + 1) _).val = (f j _).val
      rw [f1, f1, row_succ h]
end
end Registers
