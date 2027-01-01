module

public import HomotopyTypes.Gadget
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A sequence of blocks

The blocks are lines in the affine plane over a prime field with at least thirteen elements, read at
twelve different abscissas. Two of them share at most one point. They are listed in such a way that
consecutive blocks share, alternately, a point in one of two given columns. This is a closed trail
in a complete bipartite graph.
-/

namespace HomotopyTypes.Blocks

/-- The row of the `j`-th cell of the trail in the `m × m` grid. -/
def row (m j : ℕ) : ℕ := (j / 2 % m + j % 2) % m
/-- The column of the `j`-th cell of the trail. -/
def clm (m j : ℕ) : ℕ := (j / 2 % m + 2 * (j / 2 / m) + 1) % m

theorem clm_succ {m j : ℕ} (hj : j % 2 = 0) : clm m (j + 1) = clm m j := by
  unfold clm; rw [show (j + 1) / 2 = j / 2 by omega]

theorem row_succ {m j : ℕ} (hj : j % 2 = 1) : row m (j + 1) = row m j := by
  unfold row
  rw [show (j + 1) / 2 = j / 2 + 1 by omega, show (j + 1) % 2 = 0 by omega, hj, add_zero,
    Nat.mod_mod, Nat.mod_add_mod]

theorem mod_eq {m a : ℕ} (h : a < 2 * m) : a % m = if a < m then a else a - m := by
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem cell_inj {m' j j' : ℕ} (hj : j < 2 * m' * (2 * m')) (hj' : j' < 2 * m' * (2 * m'))
    (h1 : row (2 * m') j = row (2 * m') j') (h2 : clm (2 * m') j = clm (2 * m') j') : j = j' := by
  have hm : 0 < 2 * m' := by
    rcases Nat.eq_zero_or_pos m' with rfl | h
    · simp at hj
    · omega
  have bound : ∀ j, j < 2 * m' * (2 * m') → j / 2 / (2 * m') < m' := by
    intro j hj
    rw [Nat.div_lt_iff_lt_mul hm]
    have : 2 * m' * (2 * m') = 2 * (m' * (2 * m')) := by ring
    omega
  have b := bound j hj
  have b' := bound j' hj'
  have i1 := Nat.mod_lt (j / 2) hm
  have i2 := Nat.mod_lt (j' / 2) hm
  have e1 := Nat.div_add_mod (j / 2) (2 * m')
  have e2 := Nat.div_add_mod (j' / 2) (2 * m')
  unfold row at h1
  unfold clm at h2
  have key : j / 2 % (2 * m') = j' / 2 % (2 * m') ∧ j / 2 / (2 * m') = j' / 2 / (2 * m') ∧
      j % 2 = j' % 2 := by
    have k1 : j % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have k2 : j' % 2 < 2 := Nat.mod_lt _ (by norm_num)
    clear e1 e2 hj hj' bound
    generalize j / 2 % (2 * m') = i at *
    generalize j' / 2 % (2 * m') = i' at *
    generalize j / 2 / (2 * m') = ρ at *
    generalize j' / 2 / (2 * m') = ρ' at *
    generalize j % 2 = δ at *
    generalize j' % 2 = δ' at *
    rw [mod_eq (a := i + δ) (by omega), mod_eq (a := i' + δ') (by omega)] at h1
    rw [mod_eq (a := i + 2 * ρ + 1) (by omega), mod_eq (a := i' + 2 * ρ' + 1) (by omega)] at h2
    split_ifs at h1 h2 <;> omega
  rw [key.1, key.2.1, e2] at e1
  omega

/-- A sequence of `(p - 1) ^ 2` blocks. -/
theorem exists_blocks {p : ℕ} (hp : p.Prime) (h13 : 13 ≤ p) {i₀ i₁ : Color} (hi : i₀ ≠ i₁) :
    ∃ B : ℕ → Aux → Fin p,
      (∀ j < (p - 1) * (p - 1), ∀ j' < (p - 1) * (p - 1), ∀ x y, x ≠ y → B j x = B j' x →
        B j y = B j' y → j = j') ∧
      ∀ j, (j % 2 = 0 → B (j + 1) (.col i₀) = B j (.col i₀)) ∧
        (j % 2 = 1 → B (j + 1) (.col i₁) = B j (.col i₁)) := by
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨m', hm'⟩ : ∃ m', p - 1 = 2 * m' := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact ⟨(p - 1) / 2, by omega⟩
  let r : Aux → ZMod p := fun x => (x.rank : ZMod p)
  have cast_inj : ∀ a b : ℕ, a < p → b < p → (a : ZMod p) = b → a = b := by
    intro a b ha hb h
    have := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this
  have r_inj : ∀ x y, r x = r y → x = y := by
    intro x y h
    exact Aux.rank_injective (cast_inj _ _ (by have := x.rank_lt; omega)
      (by have := y.rank_lt; omega) h)
  have hr : r (.col i₀) - r (.col i₁) ≠ 0 := by
    intro h
    have := r_inj _ _ (sub_eq_zero.mp h)
    exact hi (by injection this)
  let f : ℕ → Aux → ZMod p := fun j x =>
    ((clm (p - 1) j : ZMod p) * (r x - r (.col i₁)) - (row (p - 1) j : ZMod p) *
      (r x - r (.col i₀))) / (r (.col i₀) - r (.col i₁))
  have f0 : ∀ j, f j (.col i₀) = clm (p - 1) j := by
    intro j; simp only [f, sub_self, mul_zero, sub_zero]; exact mul_div_cancel_right₀ _ hr
  have f1 : ∀ j, f j (.col i₁) = row (p - 1) j := by
    intro j
    have : f j (.col i₁) = ((row (p - 1) j : ZMod p) * (r (.col i₀) - r (.col i₁))) /
        (r (.col i₀) - r (.col i₁)) := by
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
      linear_combination h1 - (r x - r (.col i₀)) * e1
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

end HomotopyTypes.Blocks
