module
public import Remainders
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]

open Real Filter Topology HomotopyTypes.Blocks
variable {r u : ℕ}


def rate (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] (r : ℕ) :=
  r * logSize G / (((vertices q d G r - 1).choose d) : ℝ)
def rates (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] :=
  rate q d G '' Set.Ici 1
def gamma (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] :=
  sSup (rates q d G)
def scale (d : ℕ) (G : Type) (r : ℕ) := (r * logSize G)^((d:ℝ)⁻¹)
def ratio (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] (r : ℕ) :=
  (vertices q d G r:ℝ) / scale d G r

variable (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G] (q : Bool)

omit [AddCommGroup G] [Nontrivial G] in
theorem power_log (r : ℕ) : logSize (PowG G r) = r * logSize G := by
  let := Fintype.ofFinite G
  rw [logSize,logSize,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow,mul_div_assoc]

omit [AddCommGroup G] in
theorem log_pos : 0 < logSize G := zero_lt_one.trans_le (size_ge G)

omit [AddCommGroup G] in
theorem weight_pos (hr : 1 ≤ r) : 0 < (r:ℝ) * logSize G :=
  mul_pos (by exact_mod_cast (by omega : 0 < r)) (log_pos G)

theorem rows_pos (hd : 2 ≤ d) (hr : 1 ≤ r) :
    (0:ℝ) < (vertices q d G r - 1).choose d := by
  have := (feasible G q hd hr).1
  exact_mod_cast Nat.choose_pos (by omega)

theorem rate_pos (hd : 2 ≤ d) (hr : 1 ≤ r) :
    0 < rate q d G r := div_pos (weight_pos G hr) (rows_pos G q hd hr)

theorem rates_bound (hd : 2 ≤ d) : ∀ x ∈ rates q d G, x ≤ mu d := by
  rintro _ ⟨r,hr,rfl⟩
  change 1 ≤ r at hr
  obtain ⟨hn,_,T,_,⟨e⟩⟩ := feasible G q hd hr
  have h := le_maximum T d
  rw [Nat.card_congr e.toEquiv] at h
  have hw := log_le_log (show (0:ℝ) < Nat.card (PowG G r) by exact_mod_cast Nat.card_pos)
    (Nat.cast_le.mpr h)
  refine le_trans ?_ (den_le (by omega : 1 ≤ d) hn)
  unfold rate Kalai.density
  rw [← power_log]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hw (by positivity)) (by positivity)

theorem rate_le (hd : 2 ≤ d) (hr : 1 ≤ r) : rate q d G r ≤ gamma q d G :=
  le_csSup (show BddAbove (rates q d G) from ⟨_,rates_bound G q hd⟩) ⟨r,hr,rfl⟩

omit [Finite G] [Nontrivial G] in
theorem nonempty_rates (d : ℕ) : (rates q d G).Nonempty :=
  ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩

theorem bounds (hd : 2 ≤ d) : 0 < gamma q d G ∧ gamma q d G ≤ mu d :=
  ⟨(rate_pos G q hd (by decide : 1 ≤ 1)).trans_le (rate_le G q hd le_rfl),
    csSup_le (nonempty_rates G q d) (rates_bound G q hd)⟩
#print axioms bounds
end
end PowerPack
