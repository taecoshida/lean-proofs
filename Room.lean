module
public import Entropy
public import Mathlib.NumberTheory.Bertrand
@[expose] public section


/-! A single block size suffices in both regimes of the paper.
Take m = ceil (αd), s = m+1 and p just above 16α√d. -/
namespace VertexCost
noncomputable section
open Real

def room (m d : ℕ) :=
  if d = 2 then 1 else m.choose (d-2) + (m-1).choose (d-3) - 2

variable {m d : ℕ} {a : ℝ}

theorem room_half (hd : 2 ≤ d) (hm : d ≤ m) :
    m.choose (d-2) ≤ 2 * room m d := by
  unfold room
  split_ifs with h
  · simp [h]
  have h1 := Nat.choose_le_choose (d-2) (show d-2+1 ≤ m by omega)
  rw [Nat.choose_succ_self_right] at h1
  have h2 := Nat.choose_pos (show d-3 ≤ m-1 by omega)
  omega

theorem room_shift (hd : 2 ≤ d) (hm : d ≤ m) :
    m.choose d * d * (d-1) ≤ 2 * room m d * m * m := by
  have e := Nat.choose_succ_right_eq m (d-1)
  have f := Nat.choose_succ_right_eq m (d-2)
  rw [show d-1+1=d by omega] at e
  rw [show d-2+1=d-1 by omega] at f
  rw [e,mul_right_comm, f]
  exact Nat.mul_le_mul (Nat.mul_le_mul (room_half hd hm) (Nat.sub_le _ _)) (Nat.sub_le _ _)

theorem room_estimate (hd : 2 ≤ d) (hm : d ≤ m) (hu : (m:ℝ) ≤ 2*a*d) :
    (m.choose d : ℝ) ≤ 16*a^2*room m d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h : (m.choose d : ℝ) * d * ((d:ℝ)-1) ≤ 2 * (room m d:ℝ) * m * m := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (show 1 ≤ d by omega)]
    exact_mod_cast room_shift hd hm
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (d:ℝ)^2 by exact pow_pos (by linarith) _)
  calc
    _ ≤ 2*((m.choose d : ℝ) * d * ((d:ℝ)-1)) := by
      linarith only [mul_le_mul_of_nonneg_left hd' (show 0 ≤ (m.choose d : ℝ)*d by positivity)]
    _ ≤ 2*(2*(room m d:ℝ)*m*m) := by linarith only [h]
    _ = (4*(room m d:ℝ))*m^2 := by ring
    _ ≤ (4*(room m d:ℝ))*(2*a*d)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
    _ = _ := by ring

theorem capacity (hd : 2 ≤ d) (ha : 1 ≤ a) :
    ∃ m p : ℕ, d ≤ m ∧ p.Prime ∧ 13 ≤ p ∧
      4*phi a^d ≤ (((p-1)^2 * room m d : ℕ):ℝ) ∧
      ((m+1+12*p+1:ℕ):ℝ) ≤ a*d + 420*a*√d := by
  have hd0 : 0 < d := by omega
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 < a := by linarith
  let m := ⌈a*d⌉₊
  let b := ⌈16*a*√d⌉₊
  have hm : a*d ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) < a*d+1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : (d:ℝ) ≤ a*d := le_mul_of_one_le_left (by positivity) ha
  have h2 : d ≤ m := by exact_mod_cast h1.trans hm
  have h3 := room_estimate (a:=a) hd h2 (by linarith)
  have h4 : phi a ≤ phi ((m:ℝ)/d) := by
    rcases ((le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr hm).eq_or_lt with he|ht
    · exact le_of_eq (congrArg phi he)
    · exact (phi_strict ha ht).le
  have h5 : phi a ^ d ≤ 4*d*(m.choose d:ℝ) :=
    (pow_le_pow_left₀ (by unfold phi; positivity) h4 _).trans (entropy hd0 h2).2
  have h6 : 1 ≤ a*√d := one_le_mul_of_one_le_of_one_le ha (one_le_sqrt.mpr (by linarith))
  have hb : 16*a*√d ≤ (b:ℝ) := Nat.le_ceil _
  have hb' : (b:ℝ) < 16*a*√d+1 := Nat.ceil_lt_add_one (by positivity)
  have hb0 : 16 ≤ b := by exact_mod_cast (show (16:ℝ) ≤ b by linarith)
  obtain ⟨p,hp,hp1,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul b (by omega)
  refine ⟨m,p,h2,hp,by omega,?_,?_⟩
  · have hp3 : 16*a*√d ≤ ((p-1:ℕ):ℝ) :=
      hb.trans (by exact_mod_cast (show b ≤ p-1 by omega))
    rw [Nat.cast_mul,Nat.cast_pow]
    calc
      _ ≤ 4*(4*d*(16*a^2*room m d)) := by
        linarith only [h5, mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) d)]
      _ = (16*a*√d)^2*(room m d:ℝ) := by rw [mul_pow,sq_sqrt (by positivity)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp3 _) (by positivity)
  · have hp4 : (p:ℝ) ≤ 2*b := by exact_mod_cast hp2
    push_cast
    linarith only [hm',hb',hp4,h6]

end
end VertexCost
#print axioms VertexCost.capacity
