module
public import Surface
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Seeds
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p u : unitInterval}
open Density

/-- No assumption of percolation or uniqueness. The density can be chosen in
any prescribed open interval. The seed and observation scales are independent. -/
theorem two_arms (d : ℕ) (hpu : (p:ℝ) < u) (hr : 1 ≤ r) (hs : s ≤ r) :
    ∃ q : unitInterval, (p:ℝ) < q ∧ (q:ℝ) < u ∧
      (r:ℝ)*((u:ℝ)-p)*(p:ℝ)^loadSize d s * risk d q s r ≤ (3:ℝ)^d * loadSize d s := by
  obtain ⟨t,ht,ht',hcost⟩ := thin d hr
  obtain ⟨q,hq,hq',hv⟩ := small_total hpu (score d t) (b:=#(wind d t))
    (fun a => Nat.cast_nonneg _) (fun a => Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  refine ⟨q,hq,hq',?_⟩
  have hc := bulk_cost (d:=d) q hs ht ht'
  have hB : 0 < (bulk d r:ℝ) := by rw [bulk_eq]; positivity
  have hnon : 0 ≤ risk d q s r := measureReal_nonneg
  have hlow := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ p.2.1 hq.le (loadSize d s)) hnon) hB.le
  have hu := mul_le_mul_of_nonneg_left (hlow.trans hc) (mul_nonneg
    (Nat.cast_nonneg (α:=ℝ) r) (sub_nonneg.mpr hpu.le))
  have htR : (r:ℝ)*#(wind d t) ≤ (3:ℝ)^d * bulk d r := by exact_mod_cast hcost
  apply le_of_mul_le_mul_left _ hB
  calc
    _ = (r:ℝ)*((u:ℝ)-p)*((bulk d r:ℝ)*(p.val^loadSize d s * risk d q s r)) := by ring
    _ ≤ _ := hu
    _ = (loadSize d s:ℝ)*r*(((u:ℝ)-p)*total q (score d t)) := by ring
    _ ≤ (loadSize d s:ℝ)*r*#(wind d t) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (loadSize d s:ℝ)*((r:ℝ)*#(wind d t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htR (Nat.cast_nonneg _)
    _ = _ := by ring

theorem small_fork (d s : ℕ) (hp : 0 < (p:ℝ)) (hpu : (p:ℝ) < u) (K : ℝ) (hk : 0 < K) :
    ∃ R : ℕ, ∀ r ≥ R, ∃ q : unitInterval, (p:ℝ) < q ∧ (q:ℝ) < u ∧ K * risk d q s r ≤ 1 := by
  let a := ((u:ℝ)-p)*(p:ℝ)^loadSize d s
  have ha : 0 < a := mul_pos (sub_pos.mpr hpu) (pow_pos hp _)
  obtain ⟨n,hn⟩ := exists_nat_gt (K*((3:ℝ)^d*loadSize d s) / a)
  refine ⟨n+s+1,fun r hr => ?_⟩
  obtain ⟨q,hq,hq',he⟩ := two_arms d hpu (r:=r) (by omega) (show s ≤ r by omega)
  refine ⟨q,hq,hq',?_⟩
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  apply le_of_mul_le_mul_left _ (mul_pos hr' ha)
  rw [mul_one]
  have hl := (div_lt_iff₀ ha).mp (hn.trans_le (show (n:ℝ) ≤ r by exact_mod_cast (show n ≤ r by omega)))
  rw [show (r:ℝ)*a*(K * risk d q s r) =
    K*((r:ℝ)*((u:ℝ)-p)*(p:ℝ)^loadSize d s * risk d q s r) by unfold a; ring]
  exact (mul_le_mul_of_nonneg_left he hk.le).trans hl.le


end
end Seeds
#print axioms Seeds.two_arms
#print axioms Seeds.small_fork
