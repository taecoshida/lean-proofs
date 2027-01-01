module

public import TheoremT
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-!
The final form of Theorem 1.1, 2612.07427v3. Elementary two-sided bounds
on the central binomial coefficient, followed by the logarithm estimate.
All constants in the eventual error bound are explicit.
-/
open Filter Real Asymptotics
namespace VertexCounting
noncomputable section

private def b (m : ℕ) : ℝ := m.centralBinom

private theorem even_sq (m : ℕ) :
    (2*(m:ℝ)+1) * b m ^ 2 ≤ 16^m ∧
    (16:ℝ)^m ≤ (4*(m:ℝ)+1) * b m ^ 2 := by
  induction m with
  | zero => simp [b]
  | succ m ih =>
    have step : ((m:ℝ)+1)*b (m+1) = 2*(2*(m:ℝ)+1)*b m := by
      unfold b
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    rw [Nat.cast_succ, pow_succ (16:ℝ) m]
    have pos : (0:ℝ) < ((m:ℝ) + 1)^2 := by positivity
    constructor
    · apply le_of_mul_le_mul_left _ pos
      calc
        _ = (2*((m:ℝ)+1)+1) * (((m:ℝ)+1)*b (m+1))^2 := by ring
        _ = (2*((m:ℝ)+1)+1) * (2*(2*(m:ℝ)+1)*b m)^2 := by rw [step]
        _ ≤ ((m:ℝ)+1)^2 * ((2*(m:ℝ)+1) * b m ^ 2 * 16) := by
          have hpos : 0 ≤ (2*(m:ℝ)+1) * b m^2 := by positivity
          linear_combination 4 * hpos
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ih.1 (by norm_num)) pos.le
    · apply le_of_mul_le_mul_left _ pos
      calc
        _ ≤ ((m:ℝ)+1)^2 * ((4*(m:ℝ)+1) * b m ^ 2 * 16) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ih.2 (by norm_num)) pos.le
        _ ≤ (4*((m:ℝ)+1)+1) * (2*(2*(m:ℝ)+1)*b m)^2 := by
          linear_combination 4 * sq_nonneg (b m)
        _ = (4*((m:ℝ)+1)+1) * (((m:ℝ)+1)*b (m+1))^2 := by rw [step]
        _ = _ := by ring

theorem central_sq (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) * central n ^ 2 ≤ 4^n ∧
    (4:ℝ)^n ≤ 8 * n * central n ^ 2 := by
  let m := n/2
  obtain ⟨lo, hi⟩ := even_sq m
  have h1 : b m ≤ central n := by
    unfold b central
    exact_mod_cast Nat.choose_le_choose m (show 2*m ≤ n by omega)
  have h2 : central n ≤ 2 * b m := by
    have h := Nat.choose_le_choose m (show n ≤ 2*m+1 by omega)
    rw [← Nat.choose_symm_half, Nat.choose_succ_succ'] at h
    have h' := Nat.choose_le_centralBinom (m+1) m
    unfold central b
    exact_mod_cast (show n.choose m ≤ 2 * m.centralBinom by
      rw [← Nat.centralBinom_eq_two_mul_choose] at h
      omega)
  have bp : 0 ≤ b m := by unfold b; positivity
  have hp := (central_pos n).le
  have he : (4:ℝ)^(2*m) = 16^m := by rw [pow_mul]; norm_num
  rcases show n = 2*m ∨ n = 2*m+1 by omega with h | h
  · have he' : (4:ℝ)^n = 16^m := by rwa [h]
    rw [he']
    have eq : central n = b m := by
      change (n.choose m : ℝ) = b m
      rw [h]; rfl
    rw [eq]
    have hh : (n:ℝ) = 2*m := by exact_mod_cast h
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (n:ℝ) ≤ 2*m+1) (sq_nonneg _)) lo
    · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      exact hi.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · have ho : (4:ℝ)^n = 16^m * 4 := by rw [h, pow_succ, he]
    have hh : (n:ℝ) = 2*m+1 := by exact_mod_cast h
    rw [ho]
    constructor
    · calc
        _ ≤ (n:ℝ) * (2 * b m)^2 := by gcongr
        _ = (2*(m:ℝ)+1) * b m ^ 2 * 4 := by rw [hh]; ring
        _ ≤ _ := by gcongr
    · calc
        _ ≤ (4*(m:ℝ)+1) * b m ^ 2 * 4 := by gcongr
        _ = (4 * (4*(m:ℝ)+1)) * b m ^ 2 := by ring
        _ ≤ _ := mul_le_mul (by linarith) (pow_le_pow_left₀ bp h1 2) (sq_nonneg _) (by positivity)

theorem central_log (n : ℕ) (hn : 1 ≤ n) :
    2 * log (central n) + log n ≤ 2 * n * log 2 ∧
    2 * n * log 2 ≤ 3 * log 2 + 2 * log (central n) + log n := by
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have pc := central_pos n
  obtain ⟨l, u⟩ := central_sq n hn
  have hl := Real.log_le_log (by positivity) l
  have hu := Real.log_le_log (by positivity) u
  have h4 : log ((4:ℝ)^n) = n * (2 * log 2) := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow, log_pow]; norm_num
  rw [h4, log_mul (by positivity) (by positivity), log_pow] at hl
  rw [h4, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, show (8:ℝ) = 2^3 by norm_num, log_pow] at hu
  norm_num at hl hu
  constructor <;> linarith

def residual (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  log (bits (x n)) / log 2 - ((n:ℝ) - bits n / 2)

theorem loglog_bound {x : ℕ → ℕ} (hx : ∀ n, 27 ≤ n → 2 ^ capacity n ≤ x n)
    (hu : ∀ᶠ n in atTop, bits (x n) / central n < 2) :
    ∀ᶠ n in atTop, |residual x n| ≤ 17 := by
  filter_upwards [eventual_lower hx (c := 1 / 32768) (by norm_num), hu, eventually_ge_atTop 1]
    with n l u hn
  have pc := central_pos n
  have p2 : 0 < log 2 := log_pos (by norm_num)
  have ll : central n ≤ 2^15 * bits (x n) := by linarith [(lt_div_iff₀ pc).mp l]
  have pb : 0 < bits (x n) := by linarith
  have a := log_le_log pc ll
  have b' := log_le_log pb ((div_lt_iff₀ pc).mp u).le
  rw [log_mul (by positivity) pb.ne', log_pow] at a
  rw [log_mul (by positivity) pc.ne'] at b'
  norm_num at a
  obtain ⟨q, r⟩ := central_log n hn
  unfold residual
  change |log (bits (x n)) / log 2 - ((n:ℝ) - log n / log 2 / 2)| ≤ 17
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem double_log (hi : OrderInvariant) (hk : Kleitman) :
    residual h =O[atTop] (fun _ => (1:ℝ)) := by
  apply IsBigO.of_bound 17
  filter_upwards [loglog_bound (h_lower hi) (upper_transfer hk (by norm_num))] with n hn
  simpa [Real.norm_eq_abs] using hn

end
end VertexCounting
#print axioms VertexCounting.central_sq
#print axioms VertexCounting.central_log
#print axioms VertexCounting.loglog_bound
#print axioms VertexCounting.double_log
