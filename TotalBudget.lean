module
public import ColumnBits
@[expose] public section

open Finset HomotopyTypes HomotopyTypes.Blocks Layers Triangular
namespace SingleSlot.Quantitative
noncomputable section
variable {I : Type} {d n k l : ℕ}

theorem bits (A : Type) [AddCommGroup A] [Finite A] (a : Fin k → Fin l → ℕ)
    (ha : ∀ j t, 0 < a j t) (e : A ≃+ (∀ j t, ZMod (a j t))) :
    (∑ j, ∑ t, Nat.log 2 (a j t)) ≤ Nat.log 2 (Nat.card A) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [Nat.card_congr e.toEquiv,Nat.card_pi,← prod_pow_eq_pow_sum]
  refine prod_le_prod fun j _ => ?_
  rw [Nat.card_pi,← prod_pow_eq_pow_sum]
  simp only [Nat.card_zmod]
  exact prod_le_prod fun i _ => Nat.pow_log_le_self 2 (ha _ _).ne'

variable [Fintype I]
def pool (G : I → Type) := ∑ i, Nat.log 2 (Nat.card (G i))
def outlay (G : I → Type) (k : ℕ) :=
  100 * (Fintype.card I + 1) * (1 + k + pool G)

theorem label_sum (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ) :
    (∑ c, (charge b a c + 3)) =
      12 * (∑ j, ∑ t, Nat.log 2 (b j t)) + k*l*3 +
      (12 * (∑ i, ∑ j, ∑ t, Nat.log 2 (a i j t)) +
        Fintype.card I * k * ((l+1)*6+3)) := by
  have h (j : Fin k) (i : I) :
      (∑ t : K l, (12 * Nat.log 2 (orders (a i j) t) + 6)) =
        12 * (∑ t, Nat.log 2 (a i j t)) + (l+1)*6 := by
    rw [sum_add_distrib,← mul_sum,Fin.sum_univ_castSucc]
    simp [K]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [charge,h]
  conv_lhs => rhs; rw [sum_comm]
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

variable [Nonempty I]
theorem estimated (T : Type) [AddCommGroup T] [Finite T] (G : I → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)] (h : compatible T G k) {q : ℕ} (hq : k ≤ q+1)
    (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ)
    (hl : k*l ≤ pool G + k)
    (hb : ∀ j t, 0 < b j t) (ha : ∀ i j t, 0 < a i j t)
    (e : T ≃+ (∀ j t, ZMod (b j t)))
    (f : ∀ i, Nonempty (G i ≃+ (∀ j t, ZMod (a i j t)))) :
    k*(l+1)+4 + (∑ c, (charge b a c + 3)) ≤ outlay G q := by
  let i₀ := Classical.arbitrary I
  have h₀ : (∑ j, ∑ t, Nat.log 2 (b j t)) ≤ pool G :=
    (bits T b hb e).trans ((Nat.log_mono_right (card_mono T G h i₀)).trans
      (single_le_sum (f:=fun i => Nat.log 2 (Nat.card (G i))) (fun _ _ => Nat.zero_le _)
        (mem_univ i₀)))
  have h₁ : (∑ i, ∑ j, ∑ t, Nat.log 2 (a i j t)) ≤ pool G :=
    sum_le_sum fun i _ => bits (G i) (a i) (ha i) (f i).some
  have h₂ := Nat.mul_le_mul_left (Fintype.card I) hl
  rw [label_sum,outlay]
  nlinarith only [h₀,h₁,h₂,hl,hq,Nat.mul_le_mul_left (Fintype.card I) hq,Nat.zero_le q,Nat.zero_le (Fintype.card I * q),Nat.zero_le k,Nat.zero_le (pool G),Nat.zero_le (Fintype.card I),
    Nat.zero_le (Fintype.card I * k),Nat.zero_le (Fintype.card I * pool G)]

omit [Nonempty I] in
theorem outlay_le (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)] (k : ℕ) :
    (outlay G k : ℝ) ≤ 100 * ((Fintype.card I:ℝ)+1) * budget G k := by
  unfold outlay budget pool
  push_cast
  gcongr
  exact size_floor _

end
end SingleSlot.Quantitative
#print axioms SingleSlot.Quantitative.estimated
#print axioms SingleSlot.Quantitative.outlay_le
