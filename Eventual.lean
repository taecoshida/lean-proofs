module
public import Intersection
@[expose] public section

/-! Common intersection criterion without the numerical size bound.
The conclusion holds for every sufficiently large vertex count. -/
open HomotopyTypes Layers Filter
namespace SingleSlot
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {k d : ℕ}
variable (T : Type) [AddCommGroup T] [Finite T]
  (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]

theorem coincident_offset (h : compatible T G 0) :
    ∃ N, ∀ d : ℕ, 2 ≤ d → ∀ n : ℕ, d+N ≤ n → ∃ (Y : Faces n) (e : Options n 0 I), Joint d T G Y e := by
  have hp : compatible T G 1 := by
    intro i p t
    have := h i p t
    omega
  obtain ⟨N,hN⟩ := realization_offset Nat.one_pos T G hp
  refine ⟨N,fun d hd n hn => ?_⟩
  obtain ⟨Z,g,r,_⟩ := hN d hd n hn
  let i₀ := Classical.arbitrary I
  let Y := diagonalTree Z g i₀
  let e : Options n 0 I := fun p => Fin.elim0 p.1
  have he (s : Fin 0 → I) : filled Y e s = Y := by
    have eq : picks s = ∅ := by ext; simp [picks]
    rw [filled,eq,Set.image_empty,Set.union_empty]
  have tr : RealizesTree d Y T := change_group (r.targets i₀) (no_slot T G h i₀).some
  have hu := tr.2.2.2.2.2.2.2.1.some
  refine ⟨Y,e,⟨⟨r.size,tr.2.2.1,fun p => Fin.elim0 p.1,
    fun p => Fin.elim0 p.1,?_⟩,⟨hu.trans AddEquiv.uniqueProd.symm⟩,?_⟩⟩
  · intro s
    rw [he]
    exact change_group tr hu.symm
  · intro i
    rw [diagonalTree,he]
    exact change_group tr (no_slot T G h i).some.symm

theorem simultaneous_offset (h : compatible T G k) :
    ∃ N, ∀ d : ℕ, 2 ≤ d → ∀ n : ℕ, d+N ≤ n → ∃ (Y : Faces n) (e : Options n k I), Joint d T G Y e := by
  by_cases hk : 0 < k
  · obtain ⟨N,hN⟩ := realization_offset hk T G h
    refine ⟨N,fun d hd n hn => ?_⟩
    obtain ⟨Z,g,r,_⟩ := hN d hd n hn
    exact ⟨Z,g,r⟩
  have : k = 0 := by omega
  subst k
  exact coincident_offset T G h

theorem simultaneous (hd : 2 ≤ d) (h : compatible T G k) :
    ∀ᶠ n : ℕ in atTop, ∃ (Y : Faces n) (e : Options n k I), Joint d T G Y e := by
  obtain ⟨N,hN⟩ := simultaneous_offset T G h
  exact eventually_atTop.mpr ⟨d+N,hN d hd⟩

def prescribed (d k n : ℕ) :=
  ∃ Z : I → Faces n, (∀ i, RealizesTree d (Z i) (G i)) ∧
  (∀ i, (tops d (⋂ j, Z j)).card + k = (tops d (Z i)).card) ∧
  Nonempty (Homology (⋂ j, Z j) d ≃+ ((Fin k → ℤ) × T))

theorem criterion [Nontrivial I] (hd : 2 ≤ d) (k : ℕ) :
    (∃ n, prescribed T G d k n) ↔ compatible T G k := by
  constructor
  · rintro ⟨n,Z,hZ,hc,⟨e⟩⟩ i p t
    have : Fact p.val.Prime := ⟨p.property⟩
    exact necessity (Set.iInter_subset Z i)
      (fun F hf => Set.mem_iInter.mpr fun j => (hZ j).2.2.1 F hf.le)
      (hc i) _ _ e (hZ i).2.2.2.2.2.2.2.1.some p.val t
  · intro h
    obtain ⟨n,Y,e,hj⟩ := (simultaneous T G hd h).exists
    refine ⟨n,diagonalTree Y e,hj.targets,?_,?_⟩
    · intro i
      rw [hj.intersection]
      exact hj.deficit _
    · rw [hj.intersection]; exact hj.commonH
end
end SingleSlot
#print axioms SingleSlot.simultaneous_offset
#print axioms SingleSlot.simultaneous
#print axioms SingleSlot.criterion
