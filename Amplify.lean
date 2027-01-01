module
public import Repeat
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

def rate (q : unitInterval) (m k : ℕ) := 1-(1-q.val^m)^k
theorem rate_nn (q : unitInterval) (m k : ℕ) : 0 ≤ rate q m k :=
  sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ q.2.1 q.2.2))
    (sub_le_self _ (pow_nonneg q.2.1 _)))
theorem rate_one (q : unitInterval) (m k : ℕ) : rate q m k ≤ 1 :=
  sub_le_self _ (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ q.2.1 q.2.2)) _)
theorem odds_nn (T W U D : World d) (p q : unitInterval) (t : ℕ) :
    0 ≤ odds T W U D p q t :=
  lower fun _ _ => lower fun _ _ => lower fun _ _ => mark_pos _

variable {e a b : ℝ} {m j k ℓ : ℕ}
theorem attempts (hd : 1 ≤ d) (hn : 1 ≤ n) (hw : n^d ≤ #W)
    (hc : chamber T W U r) (h : plentiful d p e r) (he : 0 < e) (he' : e < 1)
    (hp : p.val < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcost : a ≤ 1-e-(1-q.val)^m-toll d m p * e) (hl : count T W U < t)
    (hs : 4*d*((t*ℓ*quota d r + t)*quota d r) < n^(d-1))
    (ih : ∀ V F, chamber T W V r → count T W U + 1 ≤ count T W V →
        #F + j*ℓ*quota d r ≤ t*ℓ*quota d r → b ≤ odds T W V F p q t)
    (hk : #D + (j*ℓ+k)*quota d r ≤ t*ℓ*quota d r) :
    rate q (quota d r) k * (b*a) ≤ odds T W U D p q t := by
  induction k generalizing D with
  | zero => simpa [rate] using odds_nn T W U D p q t
  | succ k ik =>
    have hx : 4*d*((#D + #(rest T W U ∩ nearSet W))*quota d r) < n^(d-1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.add_le_add (by omega) (Nat.le_of_lt hl)))) hs
    obtain ⟨B,hB,hD,hv,hl',h1,h2⟩ := midpoint hd hn hw hc h he he' hx
    have hh : #(D ∪ B) + (j*ℓ+k)*quota d r ≤ t*ℓ*quota d r := by
      have := card_union_le D B
      rw [← add_assoc,Nat.succ_mul] at hk
      omega
    have hq : q.val^quota d r ≤ pr T q (fun Z => B ⊆ Z) := by
      rw [prob_cube q (hB.trans sdiff_subset)]
      exact pow_le_pow_of_le_one q.2.1 q.2.2 hv
    have hi := wager (c:=b*a)
      (mul_le_of_le_one_left (mul_nonneg hb ha) (rate_one _ _ _)) hq (ik hh)
    have ht : U ⊆ T := hc.2.1.trans sdiff_subset
    have hw' := hi (fun Z hZ =>
      (mul_le_mul_of_nonneg_left (hcost.trans (enough hp q ht m h1 h2)) hb).trans
        (on_win ht hl' hB hD hZ (fun _ _ hg =>
          ih _ _ (smaller hc sdiff_subset) (plus_one hc.2.1 hg.1)
            (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ k)) _) hh))))
    refine le_trans (le_of_eq ?_) hw'
    unfold rate
    rw [pow_succ]
    ring

theorem amplify (hd : 1 ≤ d) (hn : 1 ≤ n) (hw : n^d ≤ #W)
    (hc : chamber T W U r) (h : plentiful d p e r) (he : 0 < e) (he' : e < 1)
    (hp : p.val < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hcost : a ≤ 1-e-(1-q.val)^m-toll d m p * e)
    (hr : b ≤ rate q (quota d r) ℓ * a)
    (hs : 4*d*((t*ℓ*quota d r + t)*quota d r) < n^(d-1))
    (ht : t ≤ count T W U + j)
    (hk : #D + j*ℓ*quota d r ≤ t*ℓ*quota d r) :
    b^j ≤ odds T W U D p q t := by
  induction j generalizing U D with
  | zero => rw [free (by omega : t ≤ count T W U),pow_zero]
  | succ j ih =>
    by_cases hl : t ≤ count T W U
    · rw [free hl];exact pow_le_one₀ hb hb'
    rw [Nat.succ_mul] at hk
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_left hr (pow_nonneg hb _)).trans ?_
    rw [mul_left_comm]
    exact attempts hd hn hw hc h he he' hp ha (pow_nonneg hb j) hcost (by omega) hs
      (fun _ _ hc' hi hh => ih hc' (by omega) hh) hk

end
end Shore
#print axioms Shore.amplify
