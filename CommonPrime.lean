module
public import PrimeSlots
public import Minima
@[expose] public section


/-! Every finite abelian group has a decomposition suitable for the
sharp exchange construction, with the same digit budget. -/
open Finset Real HomotopyTypes HomotopyTypes.Blocks
namespace Layers
noncomputable section
theorem active {I : Type} (p n : I → ℕ) :
    Nonempty ((∀ i, ZMod (p i ^ n i)) ≃+
      (∀ i : {i // n i ≠ 0}, ZMod (p i.val ^ n i.val))) := by
  let f : (∀ i, ZMod (p i ^ n i)) →+ (∀ i : {i // n i ≠ 0}, ZMod (p i.val ^ n i.val)) :=
    { toFun := fun x i => x i.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y he
    funext i
    by_cases hi : n i ≠ 0
    · exact congrFun he ⟨i,hi⟩
    · exact (ZMod.subsingleton_iff.mpr (show p i ^ n i = 1 by simp [not_ne_iff.mp hi])).elim _ _
  · intro y
    refine ⟨fun i => if h : n i ≠ 0 then y ⟨i,h⟩ else 0,?_⟩
    funext i
    simp [f,i.property]

theorem common_prime (G : Type) [AddCommGroup G] [Finite G] :
    ∃ (r q : ℕ) (m : Fin r → ℕ), q.Prime ∧ (∀ k, 2 ≤ m k) ∧ (∀ k, q ∣ m k) ∧
      Nonempty ((∀ k, ZMod (m k)) ≃+ G) := by
  classical
  obtain ⟨I,fi,p,hp,n,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  obtain ⟨g⟩ := active p n
  obtain ⟨r,q,m,hq,hm,hd,⟨h⟩⟩ := combine (fun i : {i // n i ≠ 0} => p i.val)
    (fun i => n i.val) (fun i => hp i.val) (fun i => i.property)
  exact ⟨r,q,m,hq,hm,hd,⟨(((e.trans (DirectSum.addEquivProd _)).trans g).trans h).symm⟩⟩

theorem digit_budget {G : Type} [AddCommGroup G] [Finite G] {r : ℕ} {m : Fin r → ℕ}
    (hm : ∀ i, 2 ≤ m i) (e : (∀ k, ZMod (m k)) ≃+ G) :
    ((∑ i, Nat.clog 2 (m i) : ℕ):ℝ) ≤ 4 * logSize G := by
  have hcard : Nat.card G = ∏ i, m i := by
    rw [Nat.card_congr e.symm.toEquiv,Nat.card_pi]
    simp [Nat.card_zmod]
  have hsum : log (Nat.card G) = ∑ i, log (m i) := by
    rw [hcard,Nat.cast_prod,Real.log_prod]
    intro i _
    have := hm i
    exact_mod_cast (show m i ≠ 0 by omega)
  have hσ : ((∑ i, Nat.clog 2 (m i) : ℕ):ℝ) ≤ 4 * log (Nat.card G) := by
    rw [hsum,mul_sum,Nat.cast_sum]
    exact sum_le_sum fun i _ => clog_le_two_mul_log (hm i)
  have hG : 1 ≤ Nat.card G := Nat.card_pos
  have hl : 0 ≤ log (Nat.card G) := Real.log_nonneg (by exact_mod_cast hG)
  have h2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply hσ.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    (mul_le_of_le_one_right hl h2)
end
end Layers
#print axioms Layers.common_prime
#print axioms Layers.digit_budget
