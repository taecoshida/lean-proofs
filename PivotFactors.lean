module
public import PivotMass
@[expose] public section


/-! Product evaluation and monotonicity of the row contribution.
The discrete increment is itself a product of increasing factors. -/
open Finset intervalIntegral
namespace Pivot
noncomputable section

def fail (a : ℕ) : ℕ → ℝ
  | 0 => 1
  | r+1 => fail a r * (a * ((r:ℝ)+1)) / (1+a*((r:ℝ)+1))

def f (a r : ℕ) := 1 - fail a r
def g (a s : ℕ) := ((a:ℝ)+1) * f a s / s

theorem const_mass {I : Type} (a : ℕ) (S : Finset I) :
    mass (fun _ => a) S = f a S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero he.card_pos.ne'
      have hh := mass_rec (fun _ => a) S he
      rw [sum_congr rfl (fun i hi => show
          (a:ℝ) * (mass (fun _ => a) S - mass (fun _ => a) (S.erase i)) =
          (a:ℝ) * (mass (fun _ => a) S - f a n) by
          rw [ih _ (erase_ssubset hi),card_erase_of_mem hi,hn,Nat.succ_sub_one]),
        sum_const,nsmul_eq_mul,hn,Nat.cast_succ] at hh
      rw [hn,f,fail]
      unfold f at hh
      field_simp
      linarith only [hh]
    · simp [not_nonempty_iff_eq_empty.mp he,f,fail]

theorem f_integral (a r : ℕ) :
    f a r = 1 - ∫ x in (0:ℝ)..1, (1 - x^a)^r := by
  simpa [mass,F] using (const_mass a (univ : Finset (Fin r))).symm

def incF (a n : ℕ) := ((a:ℝ)+1) * fail a n / (1+a*((n:ℝ)+1))

theorem gain (a n : ℕ) :
    ((a:ℝ)+1) * f a (n+1) = ((a:ℝ)+1) * f a n + incF a n := by
  unfold incF f; rw [fail]; field_simp; ring

theorem incF_rec (a n : ℕ) :
    incF a (n+1) = incF a n * (a*((n:ℝ)+1) / (1+a*((n:ℝ)+2))) := by
  unfold incF; rw [fail,Nat.cast_succ]
  field_simp; ring

theorem incF_mono (n : ℕ) : (∀ a, 0 ≤ incF a n) ∧ Monotone (fun a => incF a n) := by
  induction n with
  | zero =>
    have he (a : ℕ) : incF a 0 = 1 := by unfold incF; rw [fail]; field_simp; ring
    exact ⟨fun a => by rw [he]; norm_num,fun x y _ => by simp [he]⟩
  | succ n ih =>
    constructor
    · intro a
      rw [incF_rec]; exact mul_nonneg (ih.1 a) (by positivity)
    intro a b hab
    dsimp only
    rw [incF_rec,incF_rec]
    refine mul_le_mul (ih.2 hab) ?_ (by positivity) (ih.1 _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (a:ℝ) ≤ b := by exact_mod_cast hab
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem g_mono (s : ℕ) : Monotone (fun a => g a s) := by
  intro a b hab
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  induction s with
  | zero => simp [f,fail]
  | succ n ih =>
    rw [gain,gain]
    exact add_le_add ih ((incF_mono n).2 hab)
end
end Pivot
#print axioms Pivot.const_mass
#print axioms Pivot.g_mono
