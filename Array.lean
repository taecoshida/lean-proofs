module
public import OpenMass
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

variable {i j h N m k : ℕ}

abbrev Dir (d : ℕ) := ↥(box (0 : Site d) 1)
def rows (d h : ℕ) := ((2*(8+h)+1)^d)^Fintype.card (Dir d) + 1
def centre (n i : ℕ) (e : Site d) := embed (8*(i*n)) e
def cloud (s h N n i : ℕ) (A : World d) (e : Dir d) :=
  live (centre n i e.val) s (h*(N*n)) A
def pairOK (s h N n : ℕ) (ij : ℕ × ℕ) (A : World d) :=
  ij.1 < ij.2 ∧ ∀ e : Dir d, ∃ z ∈ cloud s h N n ij.1 A e, z ∈ cloud s h N n ij.2 A e
def ample (s h N n : ℕ) (A : World d) :=
  ∀ i < N, ∀ e : Dir d, (N*n)^d ≤ #(cloud s h N n i A e)

theorem centre_bound (e : Dir d) (hi : i < N) (n : ℕ) :
    inside (centre n i e.val) 0 (8*(N*n)) := by
  intro j
  have he := box_mem.mp e.property j
  simp at he
  have hl := Nat.mul_le_mul_right n hi.le
  simp only [centre,embed,Pi.zero_apply,sub_zero,Int.natAbs_mul,Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ he).trans (by omega)

theorem fit (e : Dir d) (hi : i < N) (A : World d) :
    cloud s h N n i A e ⊆ box 0 ((8+h)*(N*n)) := by
  intro y hy
  have hy' : y ∈ box (centre n i e.val) (h*(N*n)) := (mem_inter.mp (mem_inter.mp hy).2).2
  exact box_mem.mpr (concat (box_mem.mp hy') (centre_bound e hi n) (by rw [add_mul];omega))

theorem volume_gap (d h m : ℕ) (hm : 1 ≤ m) :
    #(box (0 : Site d) ((8+h)*m)) ^ Fintype.card (Dir d) <
      rows d h * (m^d) ^ Fintype.card (Dir d) := by
  rw [volume]
  have he : 2*((8+h)*m)+1 ≤ (2*(8+h)+1)*m := by nlinarith
  refine lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.pow_le_pow_left he _) _) ?_
  rw [mul_pow,mul_pow]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)

theorem overlap (hn : 1 ≤ n) (hh : ample s h (rows d h) n A) :
    ∃ ij ∈ range (rows d h) ×ˢ range (rows d h), pairOK s h (rows d h) n ij A := by
  have hr : 1 ≤ rows d h := by unfold rows;omega
  obtain ⟨i,hi,j,hj,hl,hh⟩ := pigeon _ (fun i => cloud s h (rows d h) n i A)
    (fun _ hi e => fit e hi A) hh (volume_gap d h _ (Nat.mul_pos hr hn))
  exact ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,hl,hh⟩

theorem live_mono (x : Site d) (s r : ℕ) (ha : A ⊆ B) : live x s r A ⊆ live x s r B :=
  inter_subset_inter (grow (inter_subset_inter ha (Subset.refl _)) (Subset.refl _))
    (inter_subset_inter ha (Subset.refl _))

theorem pair_mono (ij : ℕ × ℕ) (ha : A ⊆ B) (hh : pairOK s h N n ij A) :
    pairOK s h N n ij B := by
  refine ⟨hh.1,fun e => ?_⟩
  obtain ⟨z,hz,hz'⟩ := hh.2 e
  exact ⟨z,live_mono _ _ _ ha hz,live_mono _ _ _ ha hz'⟩

theorem root {ι : Type} (P : ι → World d → Prop) (I : Finset ι)
    (hm : ∀ i, ∀ ⦃A B⦄, A ⊆ B → P i B → P i A)
    {a : ℝ} (ha : 0 < a) (he : pr T p (fun A => ∀ i ∈ I, P i A) < a^#I) :
    ∃ i ∈ I, pr T p (P i) < a := by
  by_contra! hh
  apply he.not_ge
  clear he
  induction I using Finset.induction_on with
  | empty => simp [pr,mark]
  | insert i I hi ih =>
    rw [card_insert_of_notMem hi,pow_succ']
    have h := ih (fun j hj => hh _ (mem_insert_of_mem hj))
    refine (mul_le_mul (hh i (mem_insert_self _ _)) h (pow_nonneg ha.le _) (nn _ _ _)).trans ?_
    refine (harris p _ _ (hm i) (fun _ _ hv h' j hj => hm j hv (h' j hj)) T).trans ?_
    exact pm p fun A _ h' => by simpa using h'

theorem good_pair (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (he : pr T p (fun A => ¬ample s h (rows d h) n A) < a^(rows d h * rows d h)) :
    ∃ i < rows d h, ∃ j < rows d h, i < j ∧
      pr T p (fun A => ¬pairOK s h (rows d h) n (i,j) A) < a := by
  let I := range (rows d h) ×ˢ range (rows d h)
  have hh : pr T p (fun A => ∀ ij ∈ I, ¬pairOK s h (rows d h) n ij A) < a^#I := by
    rw [show #I = rows d h * rows d h by simp [I]]
    refine lt_of_le_of_lt (pm _ ?_) he
    intro A _ h' hg
    obtain ⟨ij,hij,hg'⟩ := overlap hn hg
    exact h' ij hij hg'
  obtain ⟨⟨i,j⟩,hi,hj⟩ := root (fun ij A => ¬pairOK s h (rows d h) n ij A)
    I (fun ij _ _ hv => mt (pair_mono ij hv)) ha hh
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  refine ⟨i,mem_range.mp h1,j,mem_range.mp h2,?_,hj⟩
  by_contra h'
  rw [sure p (fun A => ¬pairOK s h (rows d h) n (i,j) A) (fun _ _ h => h' h.1)] at hj
  exact hj.not_ge ha'

end
end Shore
#print axioms Shore.good_pair
