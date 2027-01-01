module
public import Meet
@[expose] public section

/-! Exact free-vertex answer to the common deficit problem.
An alternative family need not prescribe the homology of its intersection. -/
open Finset Layers HomotopyTypes Filter
namespace SingleSlot
noncomputable section
variable {I : Type} [Fintype I] (G : I → Type) [∀ i, AddCommGroup (G i)]
  [∀ i, Finite (G i)] {d k n : ℕ}

def diameter := (univ : Finset (I × I)).sup fun p => dist (G p.1) (G p.2)

omit [∀ i, Finite (G i)] in
theorem diameter_bound (i j : I) : dist (G i) (G j) ≤ diameter G := by
  let f (p : I × I) : ℕ := Layers.dist (G p.1) (G p.2)
  change f (i,j) ≤ (univ : Finset (I × I)).sup f
  exact Finset.le_sup (f:=f) (mem_univ (i,j))

def overlap (d k n : ℕ) : Prop :=
  ∃ Z : I → Faces n, (∀ i, RealizesTree d (Z i) (G i)) ∧
    ∀ i, (tops d (⋂ j, Z j)).card + k = (tops d (Z i)).card

omit [∀ i, Finite (G i)] in
theorem minimal_deficit (h : overlap G d k n) : diameter G ≤ k := by
  obtain ⟨Z,hz,hc⟩ := h
  apply Finset.sup_le
  rintro ⟨i,j⟩ _
  have e := fun q => (hz q).2.2.2.2.2.2.2.1.some
  exact (dist_equiv (e i) (e j)).symm.le.trans
    (diameter_lower Z (fun q _ h' => (hz q).2.2.1 _ h'.le) hc i j)

theorem common_target [Nonempty I] (h : diameter G ≤ k) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T), compatible T G k := by
  apply meet_group
  intro i j p t
  have hh := (gap_at (A:=G i) (H:=G j) p t).1
  exact hh.trans (Nat.add_le_add_left ((diameter_bound G i j).trans h) _)

theorem deficit_iff [Nontrivial I] (hd : 2 ≤ d) (k : ℕ) :
    (∃ n, overlap G d k n) ↔ diameter G ≤ k := by
  constructor
  · rintro ⟨_,hh⟩; exact minimal_deficit G hh
  intro h
  obtain ⟨T,_,_,ht⟩ := common_target G h
  obtain ⟨n,Z,hz,hc,_⟩ := (criterion T G hd k).mpr ht
  exact ⟨n,Z,hz,hc⟩

theorem optimal [Nontrivial I] (hd : 2 ≤ d) :
    IsLeast {k | ∃ n, overlap G d k n} (diameter G) ∧
    ∀ᶠ n : ℕ in atTop, IsLeast {k | overlap G d k n} (diameter G) := by
  refine ⟨⟨(deficit_iff G hd _).mpr le_rfl,fun k hk => (deficit_iff G hd k).mp hk⟩,?_⟩
  obtain ⟨T,_,_,ht⟩ := common_target G (k:=diameter G) le_rfl
  filter_upwards [simultaneous T G hd ht] with n hn
  obtain ⟨Y,e,joint⟩ := hn
  refine ⟨⟨diagonalTree Y e,joint.targets,fun i => ?_⟩,fun _ hk => minimal_deficit G hk⟩
  rw [joint.intersection]
  exact joint.deficit _
end
end SingleSlot
#print axioms SingleSlot.minimal_deficit
#print axioms SingleSlot.deficit_iff
#print axioms SingleSlot.optimal
