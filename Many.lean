module
public import Growth
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

open Real
variable {i m L H k j : ℕ} {a b c : ℝ}
theorem any_bound {ι : Type} (p : unitInterval) (I : Finset ι) (P : ι → World d → Prop)
    (h : ∀ i ∈ I, pr T p (P i) ≤ a) : pr T p (fun A => ∃ i ∈ I, P i A) ≤ #I * a := by
  induction I using Finset.induction_on with
  | empty => simp [pr,mark]
  | insert i I hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    refine le_trans ?_ (add_le_add (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj))))
    refine le_trans ?_ (union_b p)
    apply pm
    rintro A _ ⟨j,hj,ha⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact Or.inl ha
    exact Or.inr ⟨_,hj,ha⟩

theorem advance_bound (hd : 2 ≤ d) (ha : 0 < a) (hp : exp (-a) ≤ 1-p.val)
    (hc : 0 < c) (hf : fast d L H a c) (hh : surface d p c L r)
    (hn : 1 ≤ n) (hs : S ⊆ box x (H*n))
    (hv : largeRoom T (box x (H*(n+1)+1)) r) :
    pr T p (small x S H L (n+1)) ≤ pr T p (small x S H L n) + H * exp (-(c/2))^n := by
  let P := fun j => slow S (box x (H*n+j+1)) ((L*n)^d) a (c/2*(n^(d-1):ℕ))
  have hi (j) (hj : j ∈ range H) : pr T p (P j) ≤ exp (-(c/2))^n := by
    have he := mem_range.mp hj
    refine (rim_tail hh hp hn hv (hs.trans (wider x (Nat.le_succ_of_le (Nat.le_add_right _ j))))
      (wider x (by rw [Nat.mul_succ];omega))).trans ?_
    rw [← exp_natCast_mul,exp_le_exp]
    have hl : (n:ℝ) ≤ (↑(n^(d-1):ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_self_pow (by omega : d-1 ≠ 0) n)
    nlinarith
  have h' := any_bound p (range H) P hi
  rw [card_range] at h'
  exact le_trans (pm p fun _ _ => grow_step (by omega) ha hf hn hs)
    ((union_b p).trans (add_le_add le_rfl h'))

theorem propagate (hd : 2 ≤ d) (ha : 0 < a) (hp : exp (-a) ≤ 1-p.val)
    (hc : 0 < c) (hf : fast d L H a c) (hh : surface d p c L r)
    (hm : 1 ≤ m) (hn : m ≤ n) (hv : largeRoom T (box x (H*n+1)) r) :
    pr T p (small x (box x (L*m)) H L n) ≤
      H/(1-exp (-(c/2))) * (exp (-(c/2))^m - exp (-(c/2))^n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h0 (A : World d) : ¬small x (box x (L*m)) H L m A := by
      apply not_lt_of_ge
      refine le_trans ?_ (card_le_card start)
      rw [volume]
      exact Nat.pow_le_pow_left (by omega) _
    simp [pr,mark,h0]
  | succ n hn ih =>
    have he := advance_bound hd ha hp hc hf hh (hm.trans hn)
      (wider x (Nat.mul_le_mul hf.1 hn)) hv
    refine he.trans ((add_le_add_left (ih (joined_room hv
      (wider x (by rw [Nat.mul_succ];omega)))) _).trans_eq ?_)
    have hg : 0 < 1-exp (-(c/2)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    rw [pow_succ]
    field_simp
    ring

def plentiful_reach (d H L : ℕ) (p : unitInterval) :=
  ∀ e : ℝ, 0 < e → ∃ m r : ℕ, 1 ≤ m ∧ ∀ (x : Site d) (n : ℕ), m ≤ n →
    ∀ T, largeRoom T (box x (H*n+1)) r →
      pr T p (small x (box x (L*m)) H L n) ≤ e

theorem many (hd : 2 ≤ d) (h : critical d < u.val) (hu : u.val < 1) :
    ∃ (p : unitInterval) (H L : ℕ), 0 < p.val ∧ p.val < u.val ∧
      1 ≤ L ∧ L ≤ H ∧ plentiful_reach d H L p := by
  obtain ⟨p,c,L,r,hp,hp',hc,hL,hh⟩ := tail hd h
  let a := 1/(1-p.val)
  have ha : 0 < a := one_div_pos.mpr (sub_pos.mpr (hp'.trans hu))
  obtain ⟨H,hf⟩ := choose_fast d L a hc
  refine ⟨p,H,L,hp,hp',hL,hf.1,fun e he => ?_⟩
  let z := exp (-(c/2))
  have hz : 0 < z := exp_pos _
  have hz' : z < 1 := exp_lt_one_iff.mpr (by linarith)
  have hH : 0 < (H:ℝ) := by exact_mod_cast hL.trans hf.1
  have hb : 0 < (H:ℝ)/(1-z) := div_pos hH (sub_pos.mpr hz')
  obtain ⟨m,hm⟩ := small_power hz.le hz' (div_pos he hb)
  refine ⟨m+1,r,by omega,fun x n hn T hv =>
    (propagate hd ha (base (hp'.trans hu)) hc hf hh (by omega : 1 ≤ m+1) hn hv).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (pow_nonneg hz.le n)).trans
      (pow_le_pow_of_le_one hz.le hz'.le (Nat.le_succ m))) hb.le).trans
    ((lt_div_iff₀' hb).mp hm).le

end
end Shore
#print axioms Shore.many
