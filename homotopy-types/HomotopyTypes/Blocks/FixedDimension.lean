module

public import HomotopyTypes.Blocks.Main
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Fixed dimension

For fixed `d ≥ 2`, every nontrivial finite abelian group `G` is the only nonzero reduced homology
group of a complex on at most `C (log |G|) ^ (1 / d)` vertices with full `(d - 1)`-skeleton.
-/

open Finset

namespace HomotopyTypes.Blocks

/-- The conclusion of the realization theorem. -/
def Realizes {n : ℕ} (T : Set (Finset (Fin n))) (d : ℕ) (G : Type) [AddCommGroup G] : Prop :=
  IsComplex T ∧ (∀ F, F.card ≤ d → F ∈ T) ∧ (∀ F ∈ T, F.card ≤ d + 1) ∧
    Nonempty (Homology T d ≃+ G) ∧ ∀ j, j ≠ d → Subsingleton (Homology T j)

/-- Every number of vertices `n` with `n ^ d` at least a constant times the number of digits is
enough. -/
theorem realize_fixed {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℕ, 0 < C ∧ ∀ (r : ℕ) (m : Fin r → ℕ),
    (∀ i, 2 ≤ m i) → ∀ n : ℕ, C * (1 + ∑ i, Nat.clog 2 (m i)) ≤ n ^ d →
      ∃ T : Set (Finset (Fin n)), Realizes T d (∀ i, ZMod (m i)) := by
  refine ⟨(96 * (13 + d)) ^ d * d.factorial, by positivity, ?_⟩
  intro r m hm n hn
  have hf : 1 ≤ d.factorial := Nat.factorial_pos d
  set σ := ∑ i, Nat.clog 2 (m i) with hσ
  have hn0 : 96 * (13 + d) ≤ n := by
    have : (96 * (13 + d)) ^ d ≤ n ^ d := by
      refine le_trans ?_ hn
      calc (96 * (13 + d)) ^ d = (96 * (13 + d)) ^ d * 1 * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hf) (by omega)
    exact (Nat.pow_le_pow_iff_left (by omega)).mp this
  obtain ⟨a, ha⟩ : ∃ a, a = n / 48 := ⟨_, rfl⟩
  have ha1 : 13 + d ≤ a := by omega
  have ha2 : n ≤ 96 * a := by omega
  have ha3 : 48 * a ≤ n := by omega
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  -- the capacity
  have hcapa : d.factorial * σ ≤ a ^ d := by
    have h1 : (96 * (13 + d)) ^ d * (d.factorial * σ) ≤ 96 ^ d * a ^ d := by
      rw [← mul_pow]
      refine le_trans ?_ (hn.trans (Nat.pow_le_pow_left ha2 d))
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 : 96 ^ d * (d.factorial * σ) ≤ 96 ^ d * a ^ d :=
      le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)) h1
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  have hq : a * a ≤ (p - 1) * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨s, hs⟩ : ∃ s, n = s + 12 * p + 1 := ⟨n - 12 * p - 1, by omega⟩
  subst hs
  have hs1 : 24 * a ≤ s + 1 := by omega
  rcases Nat.eq_or_lt_of_le hd with rfl | hd3
  · refine realize_two hp (by omega) m hm (le_trans ?_ hq)
    have : (2 : ℕ).factorial = 2 := rfl
    rw [this, pow_two] at hcapa
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
    have hc3 : 1 ≤ (s - 2).choose (k + 3 - 3) := Nat.choose_pos (by omega)
    have hbig : a ^ (k + 1) + 3 * (k + 1).factorial ≤
        (k + 1).factorial * (s - 1).choose (k + 1) := by
      have h1 : (20 * a) ^ (k + 1) ≤ (k + 1).factorial * (s - 1).choose (k + 1) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        refine le_trans (Nat.pow_le_pow_left ?_ _) (Nat.pow_sub_le_descFactorial _ _)
        omega
      have h2 : (k + 1).factorial ≤ a ^ (k + 1) :=
        (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
      have h3 : 20 * a ^ (k + 1) ≤ (20 * a) ^ (k + 1) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 20)
      omega
    have hC : 3 ≤ (s - 1).choose (k + 1) := by
      have : (k + 1).factorial * 3 ≤ (k + 1).factorial * (s - 1).choose (k + 1) := by omega
      exact Nat.le_of_mul_le_mul_left this (Nat.factorial_pos _)
    refine realize_blocks hd3 (by omega) hp (by omega) m hm ?_ ?_
    · rw [show k + 3 - 2 = k + 1 by omega]; omega
    · rw [show k + 3 - 2 = k + 1 by omega]
      refine le_trans ?_ (Nat.mul_le_mul (show (s - 1).choose (k + 1) - 3 ≤ _ by omega) hq)
      have e : (k + 1).factorial * ((s - 1).choose (k + 1) - 3) ≥ a ^ (k + 1) := by
        rw [Nat.mul_sub]; omega
      have hkey : (k + 1).factorial * σ ≤
          (k + 1).factorial * (((s - 1).choose (k + 1) - 3) * (a * a)) := by
        calc (k + 1).factorial * σ
            ≤ (k + 3).factorial * σ := Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))
          _ ≤ a ^ (k + 3) := hcapa
          _ = a ^ (k + 1) * (a * a) := by ring
          _ ≤ (k + 1).factorial * ((s - 1).choose (k + 1) - 3) * (a * a) :=
              Nat.mul_le_mul_right _ e
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hkey (Nat.factorial_pos _)

theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

theorem clog_le_two_mul_log {m : ℕ} (hm : 2 ≤ m) : (Nat.clog 2 m : ℝ) ≤ 4 * Real.log m := by
  have h1 : 2 ^ (Nat.clog 2 m - 1) < m := by
    have := Nat.pow_pred_clog_lt_self 2 (show 1 < m by omega)
    simpa using this
  have h2 : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) hm
  have h3 : ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log m := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast h1.le
  have h4 : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have h5 := half_le_log_two
  rw [Nat.cast_sub h2, Nat.cast_one] at h3
  have h6 : (0 : ℝ) ≤ Nat.clog 2 m - 1 := by
    have : (1 : ℝ) ≤ Nat.clog 2 m := by exact_mod_cast h2
    linarith
  nlinarith

/-- Every nontrivial finite abelian group is realized on `O_d((log |G|) ^ (1 / d))` vertices. This is
the statement asked for in Question 2 of Newman's paper on prescribed torsion. -/
theorem realize_group {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Finite G]
    [Nontrivial G], ∃ n : ℕ, (n : ℝ) ≤ C * Real.log (Nat.card G) ^ (1 / (d : ℝ)) ∧
      ∃ T : Set (Finset (Fin n)), Realizes T d G := by
  classical
  obtain ⟨C, hC0, hC⟩ := realize_fixed hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  refine ⟨(6 * C : ℝ) ^ (1 / (d : ℝ)) + 2, ?_⟩
  intro G _ _ _
  obtain ⟨ι, hι, m', hm', ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let m : Fin (Fintype.card ι) → ℕ := fun i => m' (eι i)
  have hm : ∀ i, 2 ≤ m i := fun i => hm' (eι i)
  let e1 : G ≃+ ∀ i, ZMod (m' i) := e.trans (DirectSum.addEquivProd _)
  let e2 : (∀ i, ZMod (m' i)) ≃+ ∀ i, ZMod (m i) :=
    { Equiv.piCongrLeft' (fun i => ZMod (m' i)) eι.symm with
      map_add' := fun f g => by funext i; rfl }
  have hcard : Nat.card G = ∏ i, m i := by
    rw [Nat.card_congr (e1.trans e2).toEquiv, Nat.card_pi]
    simp [Nat.card_zmod]
  set Λ := Real.log (Nat.card G) with hΛ
  have hG : 2 ≤ Nat.card G := Finite.one_lt_card
  have hΛ1 : 1 / 2 ≤ Λ := by
    have h1 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by exact_mod_cast hG)
    exact half_le_log_two.trans h1
  have hΛs : Λ = ∑ i, Real.log (m i) := by
    rw [hΛ, hcard, Nat.cast_prod, Real.log_prod]
    intro i _
    have := hm i
    exact_mod_cast (show m i ≠ 0 by omega)
  have hσ : ((∑ i, Nat.clog 2 (m i) : ℕ) : ℝ) ≤ 4 * Λ := by
    rw [hΛs, mul_sum, Nat.cast_sum]
    exact sum_le_sum fun i _ => clog_le_two_mul_log (hm i)
  set σ := ∑ i, Nat.clog 2 (m i) with hσd
  have hC1 : (0 : ℝ) < C := by exact_mod_cast hC0
  have hy : (0 : ℝ) ≤ (C * (1 + σ) : ℕ) := Nat.cast_nonneg _
  refine ⟨⌈((C * (1 + σ) : ℕ) : ℝ) ^ (1 / (d : ℝ))⌉₊, ?_, ?_⟩
  · have h1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hy (1 / (d : ℝ)))).le
    refine h1.trans ?_
    have h2 : ((C * (1 + σ) : ℕ) : ℝ) ≤ 6 * C * Λ := by
      push_cast
      have : (1 : ℝ) + σ ≤ 6 * Λ := by linarith
      nlinarith
    have h3 : ((C * (1 + σ) : ℕ) : ℝ) ^ (1 / (d : ℝ)) ≤
        (6 * C : ℝ) ^ (1 / (d : ℝ)) * Λ ^ (1 / (d : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) (by linarith)]
      exact Real.rpow_le_rpow hy h2 (by positivity)
    have h4 : (1 : ℝ) / 2 ≤ Λ ^ (1 / (d : ℝ)) := by
      have h5 : (1 : ℝ) / 2 ≤ (1 / 2 : ℝ) ^ (1 / (d : ℝ)) := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
        have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
          (show 1 / (d : ℝ) ≤ 1 from (div_le_one (by linarith)).mpr hd1)
        rwa [Real.rpow_one] at this
      exact h5.trans (Real.rpow_le_rpow (by norm_num) hΛ1 (by positivity))
    rw [add_mul]
    linarith
  · obtain ⟨T, t1, t2, t3, ⟨t4⟩, t5⟩ := hC _ m hm
      ⌈((C * (1 + σ) : ℕ) : ℝ) ^ (1 / (d : ℝ))⌉₊ (by
        have h1 := Nat.le_ceil (((C * (1 + σ) : ℕ) : ℝ) ^ (1 / (d : ℝ)))
        have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hy _) h1 d
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy, one_div_mul_cancel hd0, Real.rpow_one,
          ← Nat.cast_pow] at h2
        exact Nat.cast_le.mp h2)
    exact ⟨T, t1, t2, t3, ⟨t4.trans (e1.trans e2).symm⟩, t5⟩

end HomotopyTypes.Blocks
