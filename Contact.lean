module
public import Amplify
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

open Filter Topology
theorem small_power {x e : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (he : 0 < e) :
    ∃ m : ℕ, x^m < e :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one hx hx').eventually (gt_mem_nhds he)).exists

theorem scale (hd : 2 ≤ d) (ℓ r : ℕ) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ n : ℕ, 1 ≤ n →
    4*d*((n^(d-1)*ℓ*quota d r + n^(d-1))*quota d r) < (L*n)^(d-1) := by
  let c := 4*d*((ℓ*quota d r + 1)*quota d r)
  refine ⟨c+1,by omega,fun n hn => ?_⟩
  rw [mul_pow,show 4*d*((n^(d-1)*ℓ*quota d r + n^(d-1))*quota d r) = c * n^(d-1) by
    unfold c;ring]
  apply Nat.mul_lt_mul_of_pos_right _ (pow_pos hn _)
  exact lt_of_lt_of_le (Nat.lt_succ_self c) (Nat.le_self_pow (by omega : d-1 ≠ 0) _)

def contacts (d : ℕ) (p q : unitInterval) (b : ℝ) :=
  ∃ r L : ℕ, 1 ≤ L ∧ ∀ (T W U : World d) (n : ℕ), 1 ≤ n → (L*n)^d ≤ #W →
    chamber T W U r → b^(n^(d-1)) ≤ odds T W U ∅ p q (n^(d-1))

theorem many_contacts (hd : 2 ≤ d) (hp : p.val < 1) (ht : 0 < theta d p)
    (hq : 0 < q.val) {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) : contacts d p q b := by
  let a := (1+b)/2
  have ha : 0 < a := by unfold a;linarith
  have ha' : a < 1 := by unfold a;linarith
  have hb'' : b < a := by unfold a;linarith
  obtain ⟨m,hm⟩ := small_power (sub_nonneg.mpr q.2.2) (sub_lt_self 1 hq) (sub_pos.mpr ha')
  let e := (1-a-(1-q.val)^m)/(1+toll d m p)
  have hq' := pow_nonneg (sub_nonneg.mpr q.2.2) m
  have hc := toll_pos d m hp
  have he : 0 < e := div_pos (by linarith) (by linarith)
  have he' : e < 1 := (div_lt_one (by linarith : 0 < 1+toll d m p)).mpr (by linarith)
  have hcost : a ≤ 1-e-(1-q.val)^m-toll d m p * e := by
    have hh : e*(1+toll d m p) = 1-a-(1-q.val)^m := div_mul_cancel₀ _ (by linarith)
    linarith
  obtain ⟨r,hr⟩ := plenty p ht (mul_pos he he)
  obtain ⟨ℓ,hℓ⟩ := small_power (sub_nonneg.mpr (pow_le_one₀ q.2.1 q.2.2))
    (sub_lt_self 1 (pow_pos hq (quota d r))) (div_pos (sub_pos.mpr hb'') ha)
  have hv : b ≤ rate q (quota d r) ℓ * a := by
    unfold rate; linarith [(lt_div_iff₀ ha).mp hℓ]
  obtain ⟨L,hL,h⟩ := scale hd ℓ r
  exact ⟨r,L,hL,fun _ _ _ n hn hw hu =>
    amplify (by omega) (Nat.mul_pos hL hn) hw hu hr he he' hp ha.le hb hb'.le hcost hv
      (h n hn) (Nat.le_add_left _ _) (by simp)⟩

end
end Shore
#print axioms Shore.many_contacts
