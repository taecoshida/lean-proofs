module
public import BlockMinor
@[expose] public section

open Finset HomotopyTypes Kalai Nibble.Blocks
open scoped Classical
namespace Assembly
noncomputable section
variable {m d k : ℕ}

open Filter Real Topology

theorem log_pos' (d m : ℕ) : 0 ≤ maxLog d (m+1) := by
  have h : (1:ℝ) ≤ maximumOrder d (m+1) := by exact_mod_cast max_positive (n:=m+1) d
  exact div_nonneg (log_nonneg h) (by positivity)

theorem log_lower {P : Finset (Level m k)} (hp : Separated d P) :
    P.card * maxLog d (k+1) ≤ maxLog d (m+1) := by
  have h : (maximumOrder d (k+1):ℝ)^P.card ≤ (maximumOrder d (m+1):ℝ) := by
    exact_mod_cast replicate hp
  have hh := max_positive (n:=k+1) d
  have h' := Real.log_le_log (by positivity) h
  rw [log_pow] at h'
  rw [maxLog,maxLog,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h' (by positivity)

theorem packed_density (hk : d ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1-ε) * density d (k+1) ≤ density d n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rodl hk he)
  filter_upwards [eventually_ge_atTop (N+d+1)] with n hn
  obtain _|n := n
  · omega
  obtain ⟨P,hP,hs⟩ := hN n (by omega)
  have hn' : (0:ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos (by omega)
  have hk' : (0:ℝ) < k.choose d := by exact_mod_cast Nat.choose_pos hk
  simp only [density,Nat.add_sub_cancel]
  rw [← mul_div_assoc]
  rw [div_le_div_iff₀ hk' hn']
  linarith only [mul_le_mul_of_nonneg_right hs (log_pos' d k),
    mul_le_mul_of_nonneg_right (log_lower hP) hk'.le]

def ratios (d : ℕ) := density d '' Set.Ici (d+1)
def mu (d : ℕ) := sSup (ratios d)

theorem ratios_nonempty (d : ℕ) : (ratios d).Nonempty := ⟨_,d+1,Set.mem_Ici.mpr le_rfl,rfl⟩
theorem ratios_upper (hd : 1 ≤ d) :
    ∀ x ∈ ratios d, x ≤ log ((d+1:ℕ):ℝ)/(2*log 2) := by
  rintro _ ⟨n,hn,rfl⟩
  exact (sandwich hd hn).2.2

theorem den_le (hd : 1 ≤ d) (hn : d+1 ≤ m) : density d m ≤ mu d :=
  le_csSup (show BddAbove (ratios d) from ⟨_,ratios_upper hd⟩) ⟨m,hn,rfl⟩

theorem limit (hd : 1 ≤ d) : Tendsto (density d) atTop (𝓝 (mu d)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨_,⟨n,hn,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup (ratios_nonempty d) hx
    change d+1 ≤ n at hn
    obtain _|n := n
    · omega
    let D := density d (n+1)
    have hp : 0 ≤ D := div_nonneg (log_pos' d n) (by positivity)
    have hh : 0 < D-x := sub_pos.mpr hlt
    let ε := (D-x)/(D+1)
    have he : 0 < ε := div_pos hh (by positivity)
    have h₁ : x < (1-ε) * D := by
      have hh' : ε * (D+1) = D-x := div_mul_cancel₀ _ (by positivity)
      linarith
    filter_upwards [packed_density (k:=n) (d:=d) (by omega) he] with i hi
    exact h₁.trans_le hi
  intro x hx
  filter_upwards [eventually_ge_atTop (d+1)] with i hi
  exact (den_le hd hi).trans_lt hx

theorem packing_limits_a (hd : 1 ≤ d) :
    Tendsto (density d) atTop (𝓝 (mu d)) ∧ L d ≤ mu d ∧ mu d ≤ log ((d+1:ℕ):ℝ)/(2*log 2) :=
  ⟨limit hd,(lower_density hd).trans_eq (limit hd).liminf_eq,csSup_le (ratios_nonempty d) (ratios_upper hd)⟩

#print axioms packing_limits_a
end
end Assembly
