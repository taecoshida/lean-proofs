module
public import Trapped
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

open Real
theorem balance (p q : unitInterval) (T V S : World d) (m : ℕ) (a : ℝ)
    (hv : V ⊆ T) (hw : ∀ W ⊆ V, m ≤ #W → exp a ≤ draw T p (weight T V W q)) :
    pr T (mix p q) (stuck V S m) ≤ exp (-a) := by
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos a),mul_comm]
  unfold pr
  rw [merged,swap p T q (fun F G => mark (stuck V S m (F ∪ G))),← dmul]
  refine le_trans (draw_mono q (fun G _ => high_price p q T V S m (exp a) hw G)) ?_
  rw [swap q T p (fun G F => payoff T V S m q F G)]
  exact upper fun F _ => low_price q T V S F m hv

theorem mix_le (p q : unitInterval) : (mix p q).val ≤ p.val + q.val := by
  simp only [mix];nlinarith [mul_nonneg p.2.1 q.2.1]
theorem mix_ge (p q : unitInterval) : p.val ≤ (mix p q).val := by
  simp only [mix];nlinarith [mul_nonneg (sub_nonneg.mpr p.2.2) q.2.1]

def finalP (d : ℕ) (p q : unitInterval) := mix (mix (budget d p q) q) q
theorem tiny (hd : 2 ≤ d) (h : p.val < u.val) :
    ∃ q : unitInterval, 0 < q.val ∧ p.val ≤ (finalP d p q).val ∧ (finalP d p q).val < u.val := by
  let a := (u.val-p.val)/(d*2+4:ℝ)
  have hp : 0 < a := div_pos (sub_pos.mpr h) (by positivity)
  have hu : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [u.2.2,p.2.1,Nat.cast_nonneg (α:=ℝ) d])
  let q : unitInterval := ⟨a,hp.le,hu⟩
  have hh (n : ℕ) : (joined q n).val ≤ n * q.val := by
    induction n with
    | zero => simp [joined]
    | succ n ih =>
      rw [joined]
      refine (mix_le _ _).trans ?_
      push_cast;linarith
  have hj : (together q (d*2)).val ≤ q.val := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d*2 ≠ 0)
    rw [hn,together]
    exact mul_le_of_le_one_left q.2.1 (together q n).2.2
  refine ⟨q,hp,(mix_ge p _).trans ((mix_ge _ _).trans (mix_ge _ _)),?_⟩
  have he : q.val * (d*2+4:ℝ) = u.val-p.val := div_mul_cancel₀ _ (by positivity)
  have h' := hh (d*2)
  push_cast at h'
  have hc : 0 < q.val := hp
  unfold finalP
  have hb : (budget d p q).val ≤ p.val + (mix (joined q (d*2)) (together q (d*2))).val := mix_le _ _
  linarith [mix_le (mix (budget d p q) q) q,mix_le (budget d p q) q,
    mix_le (joined q (d*2)) (together q (d*2))]

def surface (d : ℕ) (p : unitInterval) (c : ℝ) (L r : ℕ) :=
  ∀ (T V S : World d) (n : ℕ), 1 ≤ n → largeRoom T V r →
    pr T p (stuck V S ((L*n)^d)) ≤ exp (-(c * (n^(d-1):ℕ)))

theorem tail (hd : 2 ≤ d) (h : critical d < u.val) :
    ∃ (p : unitInterval) (c : ℝ) (L r : ℕ), 0 < p.val ∧ p.val < u.val ∧
      0 < c ∧ 1 ≤ L ∧ surface d p c L r := by
  obtain ⟨x,hx,hx'⟩ := exists_between h
  let p : unitInterval := ⟨x,(crit_bounds hd).1.trans hx.le,hx'.le.trans u.2.2⟩
  obtain ⟨q,hq,h1,h2⟩ := tiny hd (p:=p) hx'
  obtain ⟨r,L,hL,hh⟩ := at_sea hd (p:=p) (hx'.trans_le u.2.2) (supercritical p hd hx) hq
  refine ⟨finalP d p q,speed d q/2,L,r,((crit_bounds hd).1.trans_lt hx).trans_le h1,
    h2,by unfold speed;positivity,hL,fun T V S n hn hv => ?_⟩
  exact balance _ _ T V S _ _ (pad_self.trans (pad_self.trans hv))
    fun W hw hm => hh T V W n hn hm hw hv

end
end Shore
#print axioms Shore.tail
