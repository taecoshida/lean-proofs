module
public import Wide
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

variable {m L H N j k : ℕ}

def live (x : Site d) (s r : ℕ) (A : World d) :=
  reach (A ∩ box x r) (box x s) ∩ (A ∩ box x r)

theorem mass_le (x : Site d) (s r : ℕ) (A : World d) :
    #(reach (A ∩ box x r) (box x s)) ≤ (2*s+1)^d + #(live x s r A)*(d*2) := by
  have hh : reach (A ∩ box x r) (box x s) ⊆ box x s ∪ nearSet (live x s r A) := by
    intro i hi
    cases reached.mp hi with
    | start h => exact mem_union_left _ h
    | move h ha he => exact mem_union_right _ (adjacent.mpr ⟨_,
        mem_inter.mpr ⟨reached.mpr h,ha⟩,he⟩)
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add (volume _ _).le (degree _)))

theorem live_path (h : y ∈ live x s r A) :
    ∃ z, inside z x s ∧ y ∈ cluster (clip (field A) x r) z := by
  obtain ⟨hr,ha⟩ := mem_inter.mp h
  have ho (i) (hi : i ∈ A ∩ box x r) : clip (field A) x r i = true := by
    simp [clip,(mem_inter.mp hi).1,box_mem.mp (mem_inter.mp hi).2]
  clear h
  rw [reached] at hr
  induction hr with
  | start hm => exact ⟨_,box_mem.mp hm,0,rfl,ho _ ha⟩
  | move _ hb he ih =>
    obtain ⟨z,hz,t,ht⟩ := ih hb
    exact ⟨z,hz,t+1,⟨_,ht,he⟩,ho _ ha⟩

def scaleBy (d : ℕ) := d*2+1
theorem rescale (hd : 2 ≤ d) (hL : 1 ≤ L)
    (hn : 2*s+1 ≤ n) (h : (L*(scaleBy d*n))^d ≤ #(reach (A ∩ box x r) (box x s))) :
    n^d ≤ #(live x s r A) := by
  have hi : n^d*(d*2+1) ≤ (L*(scaleBy d*n))^d := by
    rw [mul_comm (n^d)]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : d ≠ 0) _)) ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hL) _
  have he := (hi.trans h).trans ((mass_le _ _ _ _).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_left hn d) _))
  rw [Nat.mul_add,Nat.mul_one] at he
  exact le_of_mul_le_mul_right (by omega : n^d*(d*2) ≤ #(live x s r A)*(d*2)) (by omega)

def bulkPaths (d h : ℕ) (p : unitInterval) :=
  ∀ e : ℝ, 0 < e → ∃ s r : ℕ, ∀ (x : Site d) (n : ℕ), 2*s+1 ≤ n →
    ∀ T, largeRoom T (box x (h*n+1)) r →
      pr T p (fun A => #(live x s (h*n) A) < n^d) ≤ e

theorem abundant_paths (hd : 2 ≤ d) (hL : 1 ≤ L) (hh : plentiful_reach d H L p) :
    bulkPaths d (H*scaleBy d) p := by
  intro e he
  obtain ⟨m,r,_,hm⟩ := hh e he
  refine ⟨L*m,r,fun x n hn T hv => ?_⟩
  rw [Nat.mul_assoc H] at hv ⊢
  have h : m ≤ scaleBy d*n := le_trans (Nat.le_mul_of_pos_left _ hL)
    (le_trans (by omega : L*m ≤ n) (Nat.le_mul_of_pos_left _ (by unfold scaleBy;omega)))
  refine le_trans (pm p ?_) (hm x _ h T hv)
  intro A _ hi
  exact lt_of_not_ge fun ht => hi.not_ge (rescale hd hL hn ht)

theorem pigeon {ι : Type} [Fintype ι] [DecidableEq ι] {a : ℕ} (B : World d)
    (G : ℕ → ι → World d) (h : ∀ j < N, ∀ e, G j e ⊆ B)
    (hl : ∀ j < N, ∀ e, a ≤ #(G j e)) (hb : #B ^ Fintype.card ι < N*a ^ Fintype.card ι) :
    ∃ i < N, ∃ j < N, i < j ∧ ∀ e, ∃ z ∈ G i e, z ∈ G j e := by
  let F := fun j => Fintype.piFinset (G j)
  let C := Fintype.piFinset (fun _ : ι => B)
  have hh : (range N).biUnion F ⊆ C := by
    intro f hf
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hf
    exact Fintype.mem_piFinset.mpr fun e => h i (mem_range.mp hi) e (Fintype.mem_piFinset.mp hm e)
  have pair : ¬(↑(range N) : Set ℕ).PairwiseDisjoint F := by
    intro he
    have hc := card_le_card hh
    rw [card_biUnion he] at hc
    have hC : #C = #B ^ Fintype.card ι := by simp [C,Fintype.card_piFinset]
    have hs : N*a ^ Fintype.card ι ≤ ∑ i ∈ range N, #(F i) := by
      have hv (i) (hi : i ∈ range N) : a ^ Fintype.card ι ≤ #(F i) := by
        unfold F
        rw [Fintype.card_piFinset]
        simpa using (prod_le_prod (s:=univ) (fun e _ => hl i (mem_range.mp hi) e))
      simpa using sum_le_sum hv
    exact hb.not_ge ((hs.trans hc).trans_eq hC)
  rw [pairwiseDisjoint_iff] at pair
  push Not at pair
  obtain ⟨i,hi,j,hj,⟨f,hf⟩,hne⟩ := pair
  have h1 := Fintype.mem_piFinset.mp (mem_inter.mp hf).1
  have h2 := Fintype.mem_piFinset.mp (mem_inter.mp hf).2
  rcases lt_or_gt_of_ne hne with he|he
  · exact ⟨i,mem_range.mp hi,j,mem_range.mp hj,he,fun e => ⟨_,h1 e,h2 e⟩⟩
  exact ⟨j,mem_range.mp hj,i,mem_range.mp hi,he,fun e => ⟨_,h2 e,h1 e⟩⟩

end
end Shore
#print axioms Shore.pigeon
#print axioms Shore.abundant_paths
