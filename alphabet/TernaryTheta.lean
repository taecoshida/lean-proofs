import TernaryPhase
import D6Main
/-! The same double logarithm and maximum are used on both sides of q = 4. -/
namespace GQ.Alphabet
open Rec Q4 Filter Asymptotics

theorem ternary_at (D : ℕ) (hd : beginD ≤ D)
    {A : ℤ → ℤ → Prop} (ha : ∀ m, 0 < m → A m (3*m)) :
    Attains 3 A D (3*2^(2^exponent D+1 : ℕ)) := by
  obtain ⟨f,hf⟩ := LRDiscovery.threshold_and_growth_D6.2 D hd
  exact witness hf (ha _ (by positivity))

theorem ternary_theta {A : ℤ → ℤ → Prop} (ha : ∀ m, 0 < m → A m (3*m)) :
    (fun D : ℕ => binaryLog (binaryLog (maxHeight 3 A D))) =Θ[atTop]
      (fun D : ℕ => (D:ℝ)) := by
  have he : ∀ᶠ D : ℕ in atTop,
      ‖binaryLog (binaryLog (maxHeight 3 A D))‖ ≤ 6 * ‖(D : ℝ)‖ ∧
      ‖(D : ℝ)‖ ≤ (↑(2*scale : ℕ) : ℝ) * ‖binaryLog (binaryLog (maxHeight 3 A D))‖ := by
    filter_upwards [eventually_ge_atTop (2*(beginD+scale)),eventually_ge_atTop 1] with D hd hd'
    have low : 2^(2^exponent D : ℕ) ≤ maxHeight 3 A D := by
      refine le_trans ?_ ((ternary_at D (by omega) ha).le_max (by decide))
      rw [pow_succ]
      omega
    have hl : (2:ℝ)^(2^exponent D : ℕ) ≤ (maxHeight 3 A D : ℝ) := by exact_mod_cast low
    have hu : (maxHeight 3 A D : ℝ) ≤ (2:ℝ)^(2^(3*(D+1)) : ℕ) := by
      exact_mod_cast max_upper_binary 3 D A
    have hp : (1:ℝ) < 2^(2^exponent D : ℕ) := one_lt_pow₀ (by norm_num) (by positivity)
    have hlo := binaryLog_double_mono hp hl
    have hhi := binaryLog_double_mono (hp.trans_le hl) hu
    simp only [binaryLog_pow,Nat.cast_pow,Nat.cast_ofNat] at hlo hhi
    rw [Real.norm_of_nonneg ((Nat.cast_nonneg _).trans hlo), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    constructor
    · apply hhi.trans
      exact_mod_cast (show 3*(D+1) ≤ 6*D by omega)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (2*scale)))
      exact_mod_cast linear_exponent D hd
  exact ⟨isBigO_iff.mpr ⟨6,he.mono fun _ h => h.1⟩,
    isBigO_iff.mpr ⟨↑(2*scale : ℕ),he.mono fun _ h => h.2⟩⟩
end GQ.Alphabet
#print axioms GQ.Alphabet.ternary_theta
