module

public import Estimate

@[expose] public section
open Real Filter Topology
namespace BooleanChains

theorem kleitman (cb : ∀ n : ℕ, 1 ≤ n → (4:ℝ)^n ≤ 8 * n * (B n:ℝ)^2) :
    Tendsto (fun n => log (M n) / log 2 / (B n:ℝ)) atTop (𝓝 1) := by
  have l₂ : 0 < log 2 := log_pos (by norm_num)
  have bp (n : ℕ) : 0 < (B n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n / 2 ≤ n by omega)
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    apply Eventually.of_forall
    intro n
    apply lt_of_lt_of_le hc
    have b : (2:ℝ)^B n ≤ M n := by exact_mod_cast central_layer n
    have e := Real.log_le_log (by positivity) b
    rw [Real.log_pow] at e
    exact (le_div_iff₀ (bp n)).mpr (by rw [one_mul]; exact (le_div_iff₀ l₂).mpr e)
  · intro c hc
    let a := min ((c-1)/16) (1/8)
    have ha : 0 < a := lt_min (by linarith) (by norm_num)
    have ha' : a ≤ 1/8 := min_le_right _ _
    have hc' : 1+15*a < c := by
      have : a ≤ (c-1)/16 := min_le_left _ _
      linarith
    have gr : Tendsto (fun n : ℕ => (B n:ℝ)) atTop atTop := by
      apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
      intro n
      exact_mod_cast (show n ≤ B n by simpa [B] using Nat.choose_le_middle 1 n)
    have rt : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, gr.eventually (eventually_ge_atTop (1/a)),
      rt.eventually (eventually_ge_atTop (4/a^5))] with n hn large big
    have e := finite_estimate ha ha' hn big (cb n hn)
    have r := (div_le_iff₀ ha).mp large
    have u : log (M n) / log 2 / (B n:ℝ) ≤ 1+15*a := by
      rw [div_le_iff₀ (bp n),div_le_iff₀ l₂]
      linarith only [e,mul_le_mul_of_nonneg_right r l₂.le]
    exact u.trans_lt hc'
end BooleanChains
#print axioms BooleanChains.kleitman
