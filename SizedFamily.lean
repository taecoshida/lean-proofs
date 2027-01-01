module
public import TotalBudget
@[expose] public section

/-! Explicit finite offset for any finite family. The final conversion of
a simultaneous model to a family follows CommonFaces and Eventual. -/
open Finset HomotopyTypes HomotopyTypes.Blocks Layers Triangular
namespace SingleSlot.Quantitative
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {d n k q l : ℕ}
variable (T : Type) [AddCommGroup T] [Finite T] (G : I → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]

theorem sized_entire (hd : 2 ≤ d) (hk : 0 < k) (hq : k ≤ q+1)
    (hn : d + outlay G q ≤ n) (h : compatible T G k) :
    ∃ (Y : Faces n) (e : Options n k I), Entire d T G Y e := by
  obtain ⟨l,b,a,hl,hb,ha,hi,⟨τ⟩,f⟩ := small_arrays T G hk h
  obtain ⟨D,hD,hz,hat⟩ := rack hk l
  obtain ⟨E,g,hE,hg,he⟩ := Net.bounded_outputs (columns b a) (charge b a)
    (build_vectors b a hi ha D hz hat) hz hD
  have hsize := estimated T G h hq b a hl hb ha τ f
  have model : ∃ (Z : Faces n) (f : Labels k l I → Finset (Fin n)),
      Model d (k*(l+1)) (columns b a) Z f := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [add_comm 2 r]
    let u := n-(r+1)
    have h' := hE.grow (m:=u) (by unfold u; omega)
    have H := model_from_net (u:=columns b a) E g hg he h' (by unfold u; omega) r
    rw [show n = u+r+1 by unfold u; omega]
    exact ⟨_,_,H⟩
  obtain ⟨Z,fZ,hf⟩ := model
  have com := (unfilled (r:=fun _ => l) b hb).2.some.trans
    ((AddEquiv.refl _).prodCongr τ.symm)
  have ht := transversal (r:=fun _ => l) b a hi ha
  have go (i : I) := (ht (fun _ => i)).2.some.trans (f i).some.symm
  let Y := Z ∪ fZ '' always k l I
  let e : Options n k I := fZ ∘ Sum.inr
  have eq (S : Set (Fin k × I)) : Y ∪ e '' S = Z ∪ fZ '' total l S := by
    unfold Y e
    rw [total,Set.image_union,Set.union_assoc,Set.image_comp]
  have H (S : Set (Fin k × I)) :
      Nonempty (Homology (Y ∪ e '' S) d ≃+ quotient (columns b a) (total l S)) := by
    rw [eq]; exact hf.homology _
  have commonH := H ∅
  unfold quotient at commonH
  rw [common_span,Set.image_empty,Set.union_empty] at commonH
  have tr (s : Fin k → I) :
      RealizesTree d (filled Y e s) (Lattice k l ⧸ (chosenMap b a s).range) := by
    have fin : Finite (quotient (columns b a) (total l (picks s))) := by
      unfold quotient
      rw [chosen_span]
      have : ∀ j t, NeZero (a (s j) j t) := fun j t => ⟨(ha _ _ _).ne'⟩
      exact Finite.of_injective (ht s).2.some (ht s).2.some.injective
    have hh := hf.tree (total l (picks s)) (by rw [card_total,card_picks,mul_add,mul_one]) fin
    unfold quotient at hh
    rw [chosen_span,← eq] at hh
    exact hh
  refine ⟨Y,e,⟨⟨⟨hf.size,fun F hh => Or.inl (hf.full F hh),
    hf.distinct.comp Sum.inr_injective,?_,?_⟩,
    ⟨commonH.some.trans com⟩,fun i => change_group (tr _) (go i)⟩,l,b,a,hi,H⟩⟩
  · intro p
    refine ⟨?_,(hf.unused (.inr p)).2⟩
    rintro (hz|⟨_,⟨q,rfl⟩,he⟩)
    · exact (hf.unused _).1 hz
    have : Sum.inl q = (Sum.inr p : Labels k l I) := hf.distinct he
    contradiction
  · intro s
    exact change_group (tr s) (tr s).2.2.2.2.2.2.2.1.some.symm

theorem sized_joint (hd : 2 ≤ d) (hn : d + outlay G k ≤ n) (h : compatible T G k) :
    ∃ (Y : Faces n) (e : Options n k I), Joint d T G Y e := by
  by_cases hk : 0 < k
  · obtain ⟨Y,e,hj,_⟩ := sized_entire T G hd hk (Nat.le_succ _) hn h
    exact ⟨Y,e,hj⟩
  have : k = 0 := by omega
  subst k
  have hp : compatible T G 1 := by
    intro i p t
    have := h i p t
    omega
  obtain ⟨Z,g,r,_⟩ := sized_entire T G hd Nat.one_pos le_rfl hn hp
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

end
end SingleSlot.Quantitative
#print axioms SingleSlot.Quantitative.sized_entire
#print axioms SingleSlot.Quantitative.sized_joint
