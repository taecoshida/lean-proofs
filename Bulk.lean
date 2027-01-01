module
public import Derivative
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Seeds
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p u : unitInterval}
open Density

def fill (S : Finset (Fin n)) (x : Bits n) : Bits n := fun i => if i ∈ S then true else x i

theorem fill_next {S : Finset (Fin n)} (i : Fin n) (x : Bits n) :
    fill (insert i S) x = Function.update (fill S x) i true := by
  funext j
  by_cases e : j = i
  · subst j; simp [fill]
  simp [fill,e]

theorem apply_one (p : unitInterval) (f : Fn n) (i : Fin n) (hn : ∀ x, 0 ≤ f x) :
    (p:ℝ) * mu p (fun x => f (Function.update x i true)) ≤ mu p f := by
  unfold mu
  rw [← smul_eq_mul,← map_smul,← station _ _ i (fun x => f x.1)]
  apply Ordered.mono
  intro x
  rw [Pi.smul_apply,smul_eq_mul,binary_avg]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr p.property.2) (hn _))

theorem applied (p : unitInterval) (f : Fn n) (S : Finset (Fin n)) (hn : ∀ x, 0 ≤ f x) :
    (p:ℝ)^#S * mu p (fun x => f (fill S x)) ≤ mu p f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [show fill (∅ : Finset (Fin n)) = id by funext x i; simp [fill]]
  | @insert i S hi ih =>
    simp only [fill_next,card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (fun x => f (Function.update x i true))
      (fun _ => hn _)) p.2.1).trans (apply_one p f i hn)

theorem drop_nonneg {f : Fn n} (hf : Antitone f) (i : Fin n) (x : Bits n) : 0 ≤ dropAt f i x := by
  apply sub_nonneg.mpr
  apply hf
  intro j
  by_cases h : j = i
  · subst j; simp
  simp [Function.update_of_ne h]

def charge (p : unitInterval) (f : Fn n) (i : Fin n) := mu p (dropAt f i)

theorem charge_pos {f : Fn n} (p : unitInterval) (hf : Antitone f) (i : Fin n) :
    0 ≤ charge p f i := (Density.fixed (n:=n) p 0).symm.le.trans
      (Density.monotone p (g:=dropAt f i) (drop_nonneg hf i))

def changeBy (f : Fn n) (S : Finset (Fin n)) (x : Bits n) := f x - f (fill S x)

theorem change_pos {f : Fn n} (hf : Antitone f) (S : Finset (Fin n)) (x : Bits n) :
    0 ≤ changeBy f S x := by
  apply sub_nonneg.mpr
  apply hf
  intro j
  simp only [fill]
  split <;> simp

theorem block_derivative (p : unitInterval) (f : Fn n) (hf : Antitone f) (S : Finset (Fin n)) :
    (p:ℝ)^#S * mu p (changeBy f S) ≤ ∑ i ∈ S, charge p f i := by
  induction S using Finset.induction_on with
  | empty =>
    have e : changeBy f ∅ = fun _ => 0 := by
      funext x
      simp [changeBy,show fill (∅ : Finset (Fin n)) x = x by funext i; simp [fill]]
    simp [e,Density.fixed]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,sum_insert hi,pow_succ',mul_assoc]
    have hn : 0 ≤ mu p (changeBy f (insert i S)) :=
      (Density.fixed (n:=n) p 0).symm.le.trans
      (Density.monotone p (g:=changeBy f (insert i S)) (change_pos hf _))
    have ht : mu p (changeBy f (insert i S)) ≤
        mu p (fun x => dropAt f i (fill S x)) + mu p (changeBy f S) := by
      rw [← Density.add]
      apply Density.monotone
      intro x
      simp only [changeBy,fill_next,dropAt]
      have hh : f (fill S x) ≤ f (Function.update (fill S x) i false) := by
        apply hf
        intro j
        by_cases he : j = i
        · subst j; simp
        simp [Function.update_of_ne he]
      linarith only [hh]
    refine (mul_le_of_le_one_left (mul_nonneg (pow_nonneg p.2.1 _) hn) p.2.2).trans ?_
    have ht' := mul_le_mul_of_nonneg_left ht (pow_nonneg p.2.1 #S)
    rw [mul_add] at ht'
    exact ht'.trans (add_le_add (applied p _ S (drop_nonneg hf i)) ih)


end
end Seeds
#print axioms Seeds.block_derivative
