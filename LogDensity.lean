module
public import LargeTree
@[expose] public section

/-! A finite lower bound with no asymptotic hypotheses. -/
open Real Finset
namespace Kalai
noncomputable section

def L (d : ℕ) := log (((d+1:ℕ):ℝ)/exp 1)/(2 * log 2)
def err (d n : ℕ) := (d:ℝ) * (log n / ((n:ℝ)-1)) / (2*log 2)

theorem factorial_log (r : ℕ) (hr : 0 < r) :
    (r:ℝ) * log r - r ≤ log r.factorial := by
  have h := log_le_log (by positivity) (pow_div_factorial_le_exp (r:ℝ) (Nat.cast_nonneg (α:=ℝ) r) r)
  rw [log_div (by positivity) (by positivity),log_exp,log_pow] at h
  linarith

theorem ratio_faces {n d : ℕ} (hn : d+1 ≤ n) :
    (n:ℝ) * (n-1).choose d = (n.choose (d+1):ℝ) * ((d+1:ℕ):ℝ) := by
  have h := Nat.add_one_mul_choose_eq (n-1) d
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  exact_mod_cast h

theorem log_density {n d u : ℕ} (hd : 1 ≤ d) (hn : d+1 ≤ n) (hu : 0 < u)
    (h : ((n-1).choose d).factorial * n ^ ((n-2).choose d) ≤
        (n.choose (d+1)) ^ ((n-1).choose d) * u ^ 2) :
    ((n-1).choose d:ℝ) * (L d - err d n) ≤ log u / log 2 := by
  let R := (n-1).choose d
  let B := (n-2).choose d
  let F := n.choose (d+1)
  have hN : 0 < n := by omega
  have hR : 0 < R := Nat.choose_pos (by omega)
  have hF : 0 < F := Nat.choose_pos hn
  have h0 : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hs : (R.factorial:ℝ)*(n:ℝ)^B ≤ (F:ℝ)^R * (u:ℝ)^2 := by exact_mod_cast h
  have hl := log_le_log (by positivity) hs
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,Nat.cast_ofNat] at hl
  have he : log (n:ℝ) + log (R:ℝ) = log (F:ℝ) + log ((d+1:ℕ):ℝ) := by
    rw [← log_mul (by positivity) (by positivity),← log_mul (by positivity) (by positivity)]
    exact congrArg log (ratio_faces hn)
  have hb : (B:ℝ) = R - R * ((d:ℝ)/((n:ℝ)-1)) := by
    have h' := choose_trace n d hn (by omega)
    rw [Nat.cast_sub (show d ≤ n by omega)] at h'
    unfold B R
    field_simp
    linarith
  rw [hb] at hl
  unfold L err
  rw [log_div (by positivity) (exp_pos 1).ne',log_exp,← sub_div,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) h2]

  change (R:ℝ) * _ * log 2 ≤ _
  have hfinal : (R:ℝ) * (log ((d+1:ℕ):ℝ) - 1 - d*(log n / ((n:ℝ)-1))) ≤ log u * 2 := by
    have hmul := congrArg (fun x : ℝ => x * R) he
    simp only [div_eq_mul_inv] at hl ⊢
    linarith only [hl,factorial_log R hR,hmul]
  linarith only [mul_le_mul_of_nonneg_right hfinal (h2.le)]
end
end Kalai
#print axioms Kalai.log_density
