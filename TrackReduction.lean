module
public import CostFloor
public import Inflate
public import OptimalPair
@[expose] public section

open HomotopyTypes HomotopyTypes.Blocks Layers VertexCost Real Filter Topology
namespace SingleSlot.Quantitative
noncomputable section


def budget {I : Type} [Fintype I] (G : I → Type) (k : ℕ) :=
  1 + (k:ℝ) + ∑ i, logSize (G i)

/-- Outstanding geometric input. It receives actual separated positions, and
must produce actual simplicial complexes including all transversal choices. -/
def OnTracks (I : Type) [Fintype I] : Prop :=
  ∀ (n d k N : ℕ) (T : Type) [AddCommGroup T] [Finite T]
    (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)],
    2 ≤ d → d+4 ≤ n → compatible T G k →
    Registers.Space n (min d (n-d-2)) (Registers.w (Fintype.card I)) N →
    100 * ((Fintype.card I:ℝ)+1) * budget G k ≤ N →
    ∃ (Y : Faces n) (e : Options n k I), Joint d T G Y e

variable {I : Type} [Fintype I] [Nontrivial I] {n d k : ℕ}
variable (T : Type) [AddCommGroup T] [Finite T] (G : I → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]

omit [Nontrivial I] in
theorem base_budget (k : ℕ) : 1 ≤ budget G k := by
  have hs : 0 ≤ ∑ i, logSize (G i) := Finset.sum_nonneg fun i _ =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=G i))))
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  unfold budget
  linarith [Nat.cast_nonneg (α:=ℝ) k]

omit [Nontrivial I] in
theorem max_budget (j : I) [Nontrivial (G j)] (hj : ∀ i, logSize (G i) ≤ logSize (G j)) :
    budget G (diameter G) ≤ ((Fintype.card I:ℝ)+2) * logSize (G j) := by
  have h : ∑ i, logSize (G i) ≤ ∑ _i : I, logSize (G j) := Finset.sum_le_sum (fun i _ => hj i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  unfold budget
  linarith only [diameter_size G j hj,size_ge (G j),h]

omit [Nontrivial I] in
theorem from_tracks (hc : OnTracks I) (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hb : budget G k ≤ Registers.constant (Fintype.card I) * (n-2).choose d)
    (ht : compatible T G k) : ∃ (Y : Faces n) (e : Options n k I), Joint d T G Y e := by
  obtain ⟨N,hS,hN⟩ := Registers.program_space (Fintype.card I) hd hn (base_budget G k) hb
  exact hc n d k N T G hd hn ht hS hN

theorem fixed_criterion (hc : OnTracks I) (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hb : budget G k ≤ Registers.constant (Fintype.card I) * (n-2).choose d) :
    prescribed T G d k n ↔ compatible T G k := by
  refine ⟨fun h => (criterion T G hd k).mp ⟨_,h⟩,fun h => ?_⟩
  obtain ⟨Y,e,hj⟩ := from_tracks T G hc hd hn hb h
  refine ⟨diagonalTree Y e,hj.targets,?_,?_⟩
  · intro i
    rw [hj.intersection]
    exact hj.deficit _
  rw [hj.intersection]
  exact hj.commonH

theorem fixed_deficit (hc : OnTracks I) (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hb : budget G (diameter G) ≤ Registers.constant (Fintype.card I) * (n-2).choose d) :
    IsLeast {k | overlap G d k n} (diameter G) := by
  obtain ⟨T,_,_,ht⟩ := common_target G (k:=diameter G) le_rfl
  obtain ⟨Z,hz,he,_⟩ := (fixed_criterion T G hc hd hn hb).mpr ht
  exact ⟨⟨Z,hz,he⟩,fun _ h => minimal_deficit G h⟩

#print axioms max_budget
#print axioms from_tracks
#print axioms fixed_criterion
#print axioms fixed_deficit
end
end SingleSlot.Quantitative
