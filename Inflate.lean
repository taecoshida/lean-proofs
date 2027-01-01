module
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import FixedFamily
public import ProgramSpace
@[expose] public section

open HomotopyTypes HomotopyTypes.Blocks Layers VertexCost Real Filter Topology
namespace SingleSlot.Quantitative
noncomputable section


variable (c : ℝ)

def reserve (m : ℕ) : ℝ := max 1 (4 * ((m:ℝ) + 2) / c)
def factor (m d : ℕ) := reserve c m ^ ((d:ℝ)⁻¹) * VertexCost.loss d
def allowance (m d : ℕ) := factor c m d + 5/(d:ℝ)

theorem reserve_ge (m : ℕ) : 1 ≤ reserve c m := le_max_left _ _

theorem factor_ge (m : ℕ) {d : ℕ} (hd : 2 ≤ d) : 1 ≤ factor c m d :=
  one_le_mul_of_one_le_of_one_le (one_le_rpow (reserve_ge c m) (by positivity))
    (one_le_rpow (by exact_mod_cast (show 1 ≤ d by omega)) (by positivity))

theorem allowance_limit (m : ℕ) : Tendsto (allowance c m) atTop (𝓝 1) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hr := reserve_ge c m
  have ha : Tendsto (fun d : ℕ => reserve c m ^ ((d:ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=reserve c m)).rpow ht.inv_tendsto_atTop
      (Or.inl (by linarith : reserve c m ≠ 0))
  have hb : Tendsto VertexCost.loss atTop (𝓝 1) := by simpa using loss_limit.inv₀ one_ne_zero
  have hc : Tendsto (fun d : ℕ => 5/(d:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  change Tendsto (fun d : ℕ => factor c m d + 5/(d:ℝ)) atTop (𝓝 1)
  simpa [factor] using (ha.mul hb).add hc

theorem fit (hw : 0 < c) (m : ℕ) {a : ℝ} (ha : 1 ≤ a) {d : ℕ} (hd : 2 ≤ d) :
    ∃ n : ℕ, d+4 ≤ n ∧
      ((m:ℝ)+2)*phi a^d ≤ c * (n-2).choose d ∧
      (n:ℝ) ≤ allowance c m d * (a*d) := by
  have hd0 : 0 < d := by omega
  have hd' : (0:ℝ) < d := by positivity
  have hz : 0 < a := by linarith
  have hf := factor_ge c m hd
  have hr := reserve_ge c m
  have hx : 1 ≤ factor c m d * a := one_le_mul_of_one_le_of_one_le hf ha
  let t := ⌈factor c m d * a * d⌉₊
  have ht : factor c m d * a * d ≤ (t:ℝ) := Nat.le_ceil _
  have hn : d ≤ t := Nat.cast_le.mp ((le_mul_of_one_le_left hd'.le hx).trans ht)
  refine ⟨t+4,by omega,?_,?_⟩
  · have hp : factor c m d * phi a ≤ phi ((t:ℝ)/d) := by
      apply (growth hf ha).trans
      rcases ((le_div_iff₀ hd').mpr ht).eq_or_lt with h|h
      · exact (congrArg phi h).le
      exact (phi_strict hx h).le
    have he := (pow_le_pow_left₀ (by unfold phi; positivity : 0 ≤ factor c m d * phi a)
      hp d).trans (entropy hd0 hn).2
    have hpow : factor c m d ^ d = reserve c m * d := by
      rw [factor,VertexCost.loss,mul_pow,rpow_inv_natCast_pow (by linarith) hd0.ne',
        rpow_inv_natCast_pow (by positivity) hd0.ne']
    rw [mul_pow,hpow] at he
    have hq : 4 * ((m:ℝ) + 2) ≤ reserve c m * c :=
      (div_le_iff₀ hw).mp (le_max_right _ _)
    have hg : 0 ≤ phi a ^ d := by unfold phi; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.choose_le_choose d (show t ≤ t+4-2 by omega))) hw.le)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*d by positivity)
    linarith only [mul_le_mul_of_nonneg_right hq (mul_nonneg hd'.le hg),
      mul_le_mul_of_nonneg_right he hw.le]
  have hu : (t:ℝ) < factor c m d * a * d + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [allowance,add_mul,show 5 / (d:ℝ) * (a*d) = 5*a by field_simp]
  push_cast
  linarith

#print axioms allowance_limit
#print axioms fit
end
end SingleSlot.Quantitative
