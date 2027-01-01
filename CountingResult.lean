module

public import TopologyBridge
public import ZLogLog
public import Asymptotic

@[expose] public section

/-!
Unconditional Dedekind asymptotic and upper bound for homotopy types.
Counting distinct homology orders has matching lower and upper bounds
without a comparison theorem. The last result states the remaining
comparison hypothesis explicitly.
-/
open Filter Topology Asymptotics
namespace VertexCounting
noncomputable section

theorem dedekind_limit : Kleitman :=
  BooleanChains.kleitman fun n hn => (central_sq n hn).2

theorem upper_limsup : limsup normalized atTop ≤ 1 := by
  have lo : IsBoundedUnder (· ≥ ·) atTop normalized := by
    refine ⟨0, eventually_map.mpr (Eventually.of_forall fun n => ?_)⟩
    let X : OnVertices n := ⟨Set.univ, fun _ _ _ _ => trivial, fun _ => trivial⟩
    have p : 0 < h n :=
      (Set.ncard_pos (Set.finite_range (ht (n := n)))).mpr ⟨ht X, X, rfl⟩
    have ph : (1:ℝ) ≤ h n := by exact_mod_cast (show 1 ≤ h n from p)
    exact div_nonneg (div_nonneg (Real.log_nonneg ph)
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le) (central_pos n).le
  apply le_of_forall_gt
  intro c hc
  obtain ⟨a,ha,hb⟩ := exists_between hc
  exact lt_of_le_of_lt (limsup_le_of_le lo.isCoboundedUnder_le
    ((upper_transfer dedekind_limit ha).mono fun _ e => e.le)) hb

def orders (n : ℕ) := (Set.range (order (n := n))).ncard

theorem orders_upper (n : ℕ) : orders n ≤ dedekind n := by
  let f : OnVertices n → Set.range (order (n := n)) := fun X => ⟨order X, X, rfl⟩
  have hs : Function.Surjective f := by
    rintro ⟨_, X, rfl⟩
    exact ⟨X, rfl⟩
  unfold orders dedekind
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_surjective f hs).trans
    (Nat.card_le_card_of_injective _ (facets_injective n))

theorem orders_eventual_upper {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n in atTop, bits (orders n) / central n < c := by
  have hk := dedekind_limit
  unfold Kleitman at hk
  filter_upwards [eventually_ge_atTop 27, hk.eventually (gt_mem_nhds hc)] with n hn he
  have hx : 0 < orders n := lt_of_lt_of_le (by positivity) (order_lower hn)
  have hlog : Real.log (orders n) ≤ Real.log (dedekind n) :=
    Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast orders_upper n)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
    (central_pos n).le) he

theorem orders_theta : (fun n => bits (orders n)) =Θ[atTop] central := by
  have both : ∀ᶠ n in atTop,
      (1 / 32768 : ℝ) * central n < bits (orders n) ∧ bits (orders n) < 2 * central n := by
    filter_upwards [order_asymptotic_lower (c := 1 / 32768) (by norm_num),
      orders_eventual_upper (c := 2) (by norm_num)] with n hl hu
    exact ⟨(lt_div_iff₀ (central_pos n)).mp hl, (div_lt_iff₀ (central_pos n)).mp hu⟩
  constructor
  · apply IsBigO.of_bound 2
    filter_upwards [both] with n h'
    have hp := central_pos n
    have hb : 0 ≤ bits (orders n) := by linarith [h'.1]
    rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hb]
    exact h'.2.le
  · apply IsBigO.of_bound 32768
    filter_upwards [both] with n h'
    have hp := central_pos n
    have hb : 0 ≤ bits (orders n) := by linarith [h'.1]
    rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hb]
    linarith [h'.1]

theorem orders_double_log : ∀ᶠ n in atTop, |residual orders n| ≤ 17 :=
  loglog_bound (fun _ hn => order_lower hn) (orders_eventual_upper (by norm_num))

theorem theorem_T_of_comparison (comp : Comparison) :
    (∀ n, 27 ≤ n → (capacity n : ℝ) ≤ bits (h n)) ∧
    (3 / 2^15 ≤ liminf normalized atTop ∧
      liminf normalized atTop ≤ limsup normalized atTop ∧
      limsup normalized atTop ≤ 1) ∧
    ((fun n => bits (h n)) =Θ[atTop] central) ∧
    (residual h =O[atTop] (fun _ => (1:ℝ))) := by
  have hi := invariant_of_comparison comp
  exact ⟨fun _ hn => finite_lower hi hn, bounds hi dedekind_limit,
    logarithmic_order hi dedekind_limit, double_log hi dedekind_limit⟩

end
end VertexCounting
#print axioms VertexCounting.dedekind_limit
#print axioms VertexCounting.upper_limsup
#print axioms VertexCounting.orders_theta
#print axioms VertexCounting.orders_double_log
#print axioms VertexCounting.theorem_T_of_comparison
