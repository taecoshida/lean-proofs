module
public import Rim
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

open Real
variable {i m L H k j : ℕ} {a b c : ℝ}

theorem wider (x : Site d) (h : s ≤ r) : box x s ⊆ box x r :=
  fun _ hi => box_mem.mpr fun k => (box_mem.mp hi k).trans h
theorem joined_room (h : largeRoom T V r) (hu : U ⊆ V) : largeRoom T U r :=
  (padded_mono (padded_mono hu)).trans h

theorem rim_add (hs : S ⊆ box x i) (A : World d) :
    #(reach (A ∩ box x i) S) + #(fringe S (box x (i+1)) A) ≤
    #(reach (A ∩ box x (i+1)) S) := by
  have hg : reach (A ∩ box x i) S ⊆ reach (A ∩ box x (i+1)) S :=
    grow (inter_subset_inter (Subset.refl _) (wider _ (by omega))) (Subset.refl _)
  have hi := shell hs A
  have he : Disjoint (reach (A ∩ box x i) S) (fringe S (box x (i+1)) A) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (hi h)
  rw [← card_union_of_disjoint he]
  exact card_le_card (union_subset hg sdiff_subset)

theorem grow_or_slow (ha : 0 < a) (hs : S ⊆ box x i)
    (hm : m ≤ #(reach (A ∩ box x i) S))
    (hn : ∀ j ∈ range k, ¬slow S (box x (i+j+1)) m a b A) :
    a*m + k*b ≤ a*#(reach (A ∩ box x (i+k)) S) := by
  induction k with
  | zero => simpa using mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hm) ha.le
  | succ k ih =>
    have h1 := ih (fun j h => hn j (mem_range.mpr (by have := mem_range.mp h;omega)))
    have h2 := rim_add (hs.trans (wider x (Nat.le_add_right i k))) A
    have he : m ≤ #(reach (A ∩ box x (i+k+1)) S) :=
      hm.trans (card_le_card (grow (inter_subset_inter (Subset.refl _)
        (wider _ (by omega))) (Subset.refl _)))
    have h3 := lt_of_not_ge (fun h => hn k (mem_range.mpr (Nat.lt_succ_self _)) ⟨he,h⟩)
    have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr h2) ha.le
    rw [Nat.cast_add] at hh
    rw [← add_assoc,Nat.cast_add,Nat.cast_one]
    linarith

theorem increment (L : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (L*(n+1))^d ≤ (L*n)^d + (L^d*(2^d-1))*n^(d-1) := by
  have h (d : ℕ) (hd : 1 ≤ d) :
      (n+1)^d + n^(d-1) ≤ n^d + 2^d*n^(d-1) := by
    induction d with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
        have h1 := ih (by omega)
        simp only [Nat.add_sub_cancel] at h1 ⊢
        have h2 : (n+1)^(m+1) ≤ (2*n)^(m+1) := Nat.pow_le_pow_left (by omega) _
        rw [mul_pow] at h2
        rw [pow_succ _ (m+1),pow_succ n (m+1),pow_succ 2 (m+1)]
        have hh := Nat.mul_le_mul_right n h1
        rw [add_mul,add_mul,mul_assoc (2^(m+1)),← pow_succ n m] at hh
        linarith
  have hh : (n+1)^d ≤ n^d + (2^d-1)*n^(d-1) := by
    have he : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
    rw [Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right (n^(d-1)) he
    simp only [one_mul] at this
    have := h d hd
    omega
  rw [mul_pow,mul_pow]
  simpa only [mul_add,← mul_assoc] using Nat.mul_le_mul_left (L^d) hh

def fast (d L H : ℕ) (a c : ℝ) :=
  L ≤ H ∧ a * (↑(L^d*(2^d-1) : ℕ) : ℝ) ≤ H * (c/2)
theorem choose_fast (d L : ℕ) (a : ℝ) (hc : 0 < c) : ∃ H, fast d L H a c := by
  obtain ⟨H,hH⟩ := exists_nat_gt (a * (↑(L^d*(2^d-1) : ℕ) : ℝ) / (c/2))
  exact ⟨max L H,le_max_left _ _,(div_le_iff₀ (by positivity : 0 < c/2)).mp
    (hH.le.trans (Nat.cast_le.mpr (le_max_right _ _)))⟩

def small (x : Site d) (S : World d) (H L n : ℕ) (A : World d) :=
  #(reach (A ∩ box x (H*n)) S) < (L*n)^d

theorem grow_step (hd : 1 ≤ d) (ha : 0 < a) (hf : fast d L H a c)
    (hn : 1 ≤ n) (hs : S ⊆ box x (H*n))
    (h : small x S H L (n+1) A) :
    small x S H L n A ∨ ∃ j ∈ range H,
      slow S (box x (H*n+j+1)) ((L*n)^d) a (c/2*(n^(d-1):ℕ)) A := by
  by_contra! hh
  have hi := grow_or_slow ha hs (le_of_not_gt hh.1) hh.2
  have hv := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (increment L hd hn)) ha.le
  rw [Nat.cast_add,Nat.cast_mul _ (n^(d-1))] at hv
  have hc := mul_le_mul_of_nonneg_right hf.2 (Nat.cast_nonneg (α:=ℝ) (n^(d-1)))
  unfold small at h
  rw [Nat.mul_succ] at h
  have hl := mul_lt_mul_of_pos_left (Nat.cast_lt (α:=ℝ) |>.mpr h) ha
  linarith

end
end Shore
#print axioms Shore.grow_step
