module
public import PowerRates
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]

open Real Filter Topology HomotopyTypes.Blocks
variable {r u : ℕ}
variable (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G] (q : Bool)

theorem fast_pos (d : ℕ) {a : ℝ} (ha : 0 < a) : 0 < fast d a := by
  have := Nat.factorial_pos d
  unfold fast; positivity

theorem fast_pow (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    (fast d a)^d = (d.factorial:ℝ)/a := rpow_inv_natCast_pow (by positivity) (by omega)

omit [AddCommGroup G] in
theorem scale_pos (d : ℕ) (hr : 1 ≤ r) : 0 < scale d G r :=
  rpow_pos_of_pos (weight_pos G hr) _

omit [AddCommGroup G] in
theorem scale_tends (hd : 2 ≤ d) : Tendsto (scale d G) atTop atTop := by
  have hh : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  exact (tendsto_rpow_atTop (inv_pos.mpr hh)).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos G))

omit [AddCommGroup G] in
theorem scale_pow (hd : 2 ≤ d) (hr : 1 ≤ r) :
    scale d G r ^ d = (r:ℝ) * logSize G :=
  rpow_inv_natCast_pow (weight_pos G hr).le (by omega)

theorem lower (hd : 2 ≤ d) (hr : 1 ≤ r) :
    fast d (gamma q d G) ≤ ratio q d G r := by
  have hg := (bounds G q hd).1
  have hh := (div_le_iff₀ (rows_pos G q hd hr)).mp (rate_le G q hd hr)
  let v := vertices q d G r
  have hk : (d.factorial:ℝ) * (↑((v-1).choose d):ℝ) ≤ (v:ℝ)^d := by
    have h := Nat.descFactorial_le_pow (v-1) d
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    exact_mod_cast (h.trans (Nat.pow_le_pow_left (Nat.sub_le v 1) d))
  rw [ratio,le_div_iff₀ (scale_pos G d hr)]
  apply le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (by positivity)
  rw [mul_pow,fast_pow hd hg,scale_pow G hd hr,div_mul_eq_mul_div,div_le_iff₀ hg]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) d.factorial),
    mul_le_mul_of_nonneg_right hk hg.le]

theorem near (hd : 2 ≤ d) {y : ℝ} (hy : fast d (gamma q d G) < y) :
    ∃ (u : ℕ) (a : ℝ), 1 ≤ u ∧ 0 < a ∧ a < rate q d G u ∧ fast d a < y := by
  have hg := (bounds G q hd).1
  have hf := fast_pos d hg
  have hy' := hf.trans hy
  have hlt : (d.factorial:ℝ)/y^d < gamma q d G := by
    have hh := pow_lt_pow_left₀ hy hf.le (by omega : d ≠ 0)
    rw [fast_pow hd hg,div_lt_iff₀ hg,mul_comm] at hh
    exact (div_lt_iff₀ (by positivity)).mpr hh
  obtain ⟨a,h₁,h₂⟩ := exists_between hlt
  obtain ⟨_,⟨u,hu,rfl⟩,h₃⟩ := exists_lt_of_lt_csSup (nonempty_rates G q d) h₂
  have hf' := Nat.factorial_pos d
  have ha : 0 < a := lt_trans (by positivity) h₁
  refine ⟨u,a,hu,ha,h₃,?_⟩
  apply lt_of_pow_lt_pow_left₀ d hy'.le
  rw [fast_pow hd ha,div_lt_iff₀ ha,mul_comm]
  exact (div_lt_iff₀ (by positivity)).mp h₁

#print axioms lower
#print axioms near
end
end PowerPack
