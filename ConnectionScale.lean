module
public import Corridor
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

variable {h N : ℕ} {a : ℝ}

theorem plentiful_array (hn : 1 ≤ N) (hh : bulkPaths d h p) (ha : 0 < a) :
    ∃ s, ∀ n, 2*s+1 ≤ n → ∃ T : World d, pr T p (fun A => ¬ample s h N n A) < a := by
  let I := range N ×ˢ (univ : Finset (Dir d))
  let e := a / ((#I:ℝ)+1)
  have he : 0 < e := by unfold e;positivity
  obtain ⟨s,r,hs⟩ := hh e he
  refine ⟨s,fun n hn' => ?_⟩
  let x := fun (w : ℕ × Dir d) => centre n w.1 w.2.val
  let T := I.biUnion (fun w => padded (padded (box (x w) (h*(N*n)+1)) (r+1)) (r+2))
  let P := fun (w : ℕ × Dir d) (A : World d) => #(cloud s h N n w.1 A w.2) < (N*n)^d
  have h1 (w) (hw : w ∈ I) : pr T p (P w) ≤ e :=
    hs (x w) (N*n) (hn'.trans (Nat.le_mul_of_pos_left _ hn)) T
      (fun _ h' => mem_biUnion.mpr ⟨w,hw,h'⟩)
  have hp : pr T p (fun A => ¬ample s h N n A) ≤ #I * e := by
    refine le_trans (pm p ?_) (any_bound p I P h1)
    intro A _ h'
    unfold ample at h'
    push Not at h'
    obtain ⟨i,hi,v,hv⟩ := h'
    exact ⟨(i,v),mem_product.mpr ⟨mem_range.mpr hi,mem_univ _⟩,hv⟩
  refine ⟨T,hp.trans_lt ?_⟩
  have ha' : e*(#I+1:ℝ) = a := div_mul_cancel₀ _ (by positivity)
  linarith

theorem regular (hh : bulkPaths d h p) : wide_corridors (width h (rows d h)) d p := by
  let N := rows d h
  let k := width h N
  let b := wide_penalty k d * (#(box (0 : Site d) 1):ℝ)
  have hb : 0 < b := mul_pos (wide_penalty_pos _ _) (by rw [volume];positivity)
  let a := 1/(b+1)
  have ha : 0 < a := by unfold a;positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hn : 1 ≤ N := by unfold N rows; omega
  obtain ⟨s,hs⟩ := plentiful_array hn hh (pow_pos ha (N*N))
  refine ⟨s,fun R => ?_⟩
  let n := 2*s+1+R
  obtain ⟨T,ht⟩ := hs n (by unfold n;omega)
  obtain ⟨i,hi,j,hj,hij,hp⟩ := good_pair (by unfold n;omega : 1 ≤ n) ha ha' ht
  refine ⟨(j-i)*n,le_trans (by unfold n;omega : R ≤ n)
    (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
  have he := mul_le_mul_of_nonneg_left (likely (p:=p) (T:=T) (n:=n) (s:=s) (h:=h) hi hj)
    (wide_penalty_pos k d).le
  rw [← mul_assoc] at he
  refine he.trans ((mul_le_mul_of_nonneg_left hp.le hb.le).trans ?_)
  change b*a ≤ 1
  unfold a
  rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
  linarith

theorem supercritical_gap (hd : 2 ≤ d) (h : critical d < u.val) (hu : u.val < 1) :
    positiveGap d u := by
  obtain ⟨p,H,L,hp,hpu,hL,_,hh⟩ := many hd h hu
  exact wide_gap_of_corridors _ hd hp hpu hu (regular (abundant_paths hd hL hh))

end
end Shore
#print axioms Shore.regular
#print axioms Shore.supercritical_gap
