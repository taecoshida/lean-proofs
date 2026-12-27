import Counting

/-!
The exact limit of the two-binomial capacity from Theorem 1.1.
No assumption on Dedekind numbers or invariance of homology is used for this limit.
-/
open Filter Topology
namespace VertexCounting
noncomputable section

def central (n : ℕ) : ℝ := n.choose (n / 2)

theorem central_pos (n : ℕ) : 0 < central n := by
  unfold central
  exact_mod_cast Nat.choose_pos (show n / 2 ≤ n by omega)

theorem central_grows : Tendsto central atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro n
  unfold central
  exact_mod_cast (show n ≤ n.choose (n / 2) by simpa using Nat.choose_le_middle 1 n)

private theorem half_limit :
    Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
  have p := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_mod_div_atTop_nhds_zero_nat (show 0 < 2 by decide))).div_const 2
  rw [sub_zero] at p
  apply p.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (n : ℝ) = ((n % 2 : ℕ) : ℝ) + 2 * ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div n 2).symm
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  try dsimp
  field_simp
  all_goals linarith

private theorem step_limit (a b : ℕ) :
    Tendsto (fun n : ℕ => ((n / 2 : ℕ) - (b : ℝ)) / ((n : ℝ) - a))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := (half_limit.sub (tendsto_const_div_atTop_nhds_zero_nat (b : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ)))
    (by norm_num)
  rw [sub_zero, sub_zero, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop a] with n hn
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ha : (n : ℝ) - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hn))
  try dsimp
  rw [← sub_div, show (1:ℝ) - a / n = ((n : ℝ) - a) / n by rw [sub_div,div_self h0]]
  field_simp

def shifted (a b n : ℕ) : ℝ := ((n-a).choose (n/2-b) : ℝ) / central n

theorem shifted_limit (a b : ℕ) (hab : b ≤ a) :
    Tendsto (shifted a b) atTop (𝓝 ((1/2 : ℝ)^a)) := by
  induction a generalizing b with
  | zero =>
    have hb : b = 0 := by omega
    subst b
    rw [pow_zero]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      simp only [shifted, Nat.sub_zero]
      exact (div_self (central_pos n).ne').symm
  | succ a ih =>
    rw [pow_succ]
    cases b with
    | zero =>
      have t := (tendsto_const_nhds (x := (1:ℝ))).sub (step_limit a 0)
      rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at t
      apply ((ih 0 (Nat.zero_le a)).mul t).congr'
      filter_upwards [eventually_ge_atTop (2*a+4)] with n hn
      have ha : (n : ℝ) - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast (show a < n by omega)))
      have h := Nat.choose_mul_succ_eq (n - (a+1)) (n/2)
      rw [show n - (a+1) + 1 = n-a by omega] at h
      have hr := congrArg (fun t : ℕ => (t : ℝ)) h
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show n/2 ≤ n-a by omega),
          Nat.cast_sub (show a ≤ n by omega)] at hr
      have hc := (central_pos n).ne'
      simp only [shifted, Nat.sub_zero, Nat.cast_zero, sub_zero]
      field_simp
      all_goals linarith
    | succ b =>
      apply ((ih b (by omega)).mul (step_limit a b)).congr'
      filter_upwards [eventually_ge_atTop (2*a+4)] with n hn
      have ha : (n : ℝ) - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast (show a < n by omega)))
      have h := Nat.add_one_mul_choose_eq (n - (a+1)) (n/2-(b+1))
      rw [show n - (a+1) + 1 = n-a by omega, show n/2-(b+1)+1 = n/2-b by omega] at h
      have hr := congrArg (fun t : ℕ => (t : ℝ)) h
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show a ≤ n by omega),
          Nat.cast_sub (show b ≤ n/2 by omega)] at hr
      have hc := (central_pos n).ne'
      simp only [shifted]
      field_simp
      all_goals linarith

theorem capacity_limit :
    Tendsto (fun n => (capacity n : ℝ) / central n) atTop (𝓝 (3 / 2^15 : ℝ)) := by
  have c := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop central_grows
  have h := ((shifted_limit 14 1 (by decide)).add (shifted_limit 15 2 (by decide))).sub c
  rw [show (1/2:ℝ)^14 + (1/2)^15 - 0 = 3 / 2^15 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 27] with n hn
  simp only [shifted, capacity, Nat.cast_sub (two_le_sum hn), Nat.cast_add,
    Nat.cast_ofNat, Function.comp_apply, sub_div, add_div]

theorem eventual_lower {x : ℕ → ℕ} (hx : ∀ n, 27 ≤ n → 2 ^ capacity n ≤ x n)
    {c : ℝ} (hc : c < 3 / 2^15) :
    ∀ᶠ n in atTop, c < bits (x n) / central n := by
  filter_upwards [eventually_ge_atTop 27, capacity_limit.eventually (lt_mem_nhds hc)] with n hn hl
  exact lt_of_lt_of_le hl (div_le_div_of_nonneg_right (bits_lower (hx n hn)) (central_pos n).le)

theorem order_asymptotic_lower {c : ℝ} (hc : c < 3 / 2^15) :
    ∀ᶠ n : ℕ in atTop, c < bits (Set.range (order (n := n))).ncard / central n :=
  eventual_lower (x := fun n => (Set.range (order (n := n))).ncard) (fun _ h => order_lower h) hc

end
end VertexCounting
#print axioms VertexCounting.capacity_limit
#print axioms VertexCounting.order_asymptotic_lower
