module
public import PowerLower
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]

open Real Filter Topology HomotopyTypes.Blocks
variable {r u : ℕ}
variable (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G] (q : Bool)

def board (d : ℕ) (G : Type) (a : ℝ) (r : ℕ) := ⌈fast d a * scale d G r⌉₊ + d

variable {a : ℝ}
omit [AddCommGroup G] in
theorem available (hd : 2 ≤ d) (ha : 0 < a) (hr : 1 ≤ r) :
    r * logSize G ≤ a * ((board d G a r).choose d : ℝ) := by
  let z := fast d a * scale d G r
  let n := board d G a r
  have hz : 0 ≤ z := (mul_pos (fast_pos d ha) (scale_pos G d hr)).le
  have h1 : z ≤ ((n+1-d:ℕ):ℝ) := by
    refine (Nat.le_ceil z).trans (Nat.cast_le.mpr ?_)
    change ⌈z⌉₊ ≤ ⌈z⌉₊ + d + 1 - d
    omega
  have h2 : ((n+1-d:ℕ):ℝ)^d ≤ (d.factorial:ℝ)*n.choose d := by
    have hh := Nat.pow_sub_le_descFactorial n d
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
    exact_mod_cast hh
  have h3 := (pow_le_pow_left₀ hz h1 d).trans h2
  unfold z at h3
  rw [mul_pow,fast_pow hd ha,scale_pow G hd hr,div_mul_eq_mul_div,div_le_iff₀ ha] at h3
  have h4 : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  apply le_of_mul_le_mul_left _ h4
  change (d.factorial:ℝ) * _ ≤ (d.factorial:ℝ) * (a * (n.choose d:ℝ))
  linarith only [h3]

omit [AddCommGroup G] in
theorem board_tends (hd : 2 ≤ d) (ha : 0 < a) :
    Tendsto (board d G a) atTop atTop := by
  rw [tendsto_atTop]
  intro N
  filter_upwards [((scale_tends G hd).const_mul_atTop (fast_pos d ha)).eventually
    (eventually_gt_atTop (N:ℝ))] with r hr
  exact (Nat.lt_ceil.mpr hr).le.trans (Nat.le_add_right _ d)

theorem enough (hd : 2 ≤ d) (hu : 1 ≤ u) (ha : 0 < a) (hlt : a < rate q d G u) :
    ∀ᶠ r : ℕ in atTop, vertices q d G r ≤ board d G a r + overhead q d G u := by
  let s := rate q d G u
  let k := vertices q d G u - 1
  have hk : d ≤ k := by
    have hn := (feasible G q hd hu).1
    unfold k; omega
  have hε : 0 < 1 - a/s := sub_pos.mpr ((div_lt_one (ha.trans hlt)).mpr hlt)
  filter_upwards [eventually_gt_atTop u,(board_tends G hd ha).eventually
    (rodl hk hε)] with r hr h
  obtain ⟨P,hP,hs⟩ := h
  apply power_bound G hd hu hP hr
  let b := (r-1)/u
  have ha' : (b:ℝ)*u ≤ r := by
    exact_mod_cast (Nat.div_mul_le_self (r-1) u).trans (Nat.sub_le r 1)
  have hx : (b:ℝ) * (u * logSize G) ≤ a * ((board d G a r).choose d : ℝ) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ha' (log_pos G).le).trans (available G hd ha (by omega))
  have hs' : s * ((k.choose d):ℝ) = u * logSize G :=
    div_mul_cancel₀ _ (rows_pos G q hd hu).ne'
  rw [sub_sub_cancel] at hs
  have hb : (b:ℝ) ≤ (P.card:ℝ) := by
    apply le_of_mul_le_mul_left _ (weight_pos G hu)
    have he := mul_le_mul_of_nonneg_left hs (ha.trans hlt).le
    rw [← mul_assoc,mul_div_cancel₀ _ (ha.trans hlt).ne',← mul_assoc,hs'] at he
    rw [mul_comm]
    exact hx.trans he
  exact_mod_cast hb

#print axioms enough
end
end PowerPack
