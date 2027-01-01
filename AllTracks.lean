module
public import ScriptCost
@[expose] public section

/-! The two programs fit in the space guaranteed by the binomial capacity.
Keep the decompositions together with the simultaneous cokernel isomorphisms. -/
open Finset HomotopyTypes HomotopyTypes.Blocks Layers Triangular
namespace SingleSlot.Quantitative
noncomputable section
variable {I : Type} [Fintype I] [Nontrivial I] {d n k q l N : ℕ}
variable (T : Type) [AddCommGroup T] [Finite T] (G : I → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]

def Certified (d : ℕ) (Y : Faces n) (e : Options n k I) : Prop :=
  Joint d T G Y e ∧
  ∃ (l : ℕ) (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ),
    (∀ i j, Interlaced (a i j) (b j)) ∧
    (∀ j t, 0 < b j t) ∧ (∀ i j t, 0 < a i j t) ∧
    Nonempty (T ≃+ (∀ j t, ZMod (b j t))) ∧
    (∀ i, Nonempty (G i ≃+ (∀ j t, ZMod (a i j t)))) ∧
    ∀ S, Nonempty (Homology (Y ∪ e '' S) d ≃+ quotient (columns b a) (total l S))

theorem track_entire (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hs : Registers.Space n (min d (n-d-2)) (Registers.w (Fintype.card I)) N)
    (hk : 0 < k) (hq : k ≤ q+1) (bound : outlay G q ≤ N) (h : compatible T G k) :
    ∃ (Y : Faces n) (e : Options n k I), Certified T G d Y e := by
  obtain ⟨l,b,a,hl,hb,ha,hi,⟨τ⟩,f⟩ := small_arrays T G hk h
  have hsize := estimated T G h hq b a hl hb ha τ f
  have hc := (Film.Script.script_cost b a hi ha).trans (hsize.trans bound)
  obtain ⟨Z,fZ,hf⟩ := Film.Script.fit_model b a hd hn hs hi ha hc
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
    ⟨commonH.some.trans com⟩,fun i => change_group (tr _) (go i)⟩,l,b,a,hi,hb,ha,⟨τ⟩,f,H⟩⟩
  · intro p
    refine ⟨?_,(hf.unused (.inr p)).2⟩
    rintro (hz|⟨_,⟨q,rfl⟩,he⟩)
    · exact (hf.unused _).1 hz
    have : Sum.inl q = (Sum.inr p : Labels k l I) := hf.distinct he
    contradiction
  · intro s
    exact change_group (tr s) (tr s).2.2.2.2.2.2.2.1.some.symm

theorem track_joint (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hs : Registers.Space n (min d (n-d-2)) (Registers.w (Fintype.card I)) N)
    (bound : outlay G k ≤ N) (h : compatible T G k) :
    ∃ (Y : Faces n) (e : Options n k I), Joint d T G Y e := by
  by_cases hk : 0 < k
  · obtain ⟨Y,e,hj,_⟩ := track_entire T G hd hn hs hk (Nat.le_succ _) bound h
    exact ⟨Y,e,hj⟩
  have : k = 0 := by omega
  subst k
  have hp : compatible T G 1 := by
    intro i p t
    have := h i p t
    omega
  obtain ⟨Z,g,r,_⟩ := track_entire T G hd hn hs Nat.one_pos le_rfl bound hp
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

theorem tracks (J : Type) [Fintype J] [Nontrivial J] : OnTracks J := by
  intro n d k N T _ _ G _ _ hd hn h hs hb
  apply track_joint T G hd hn hs _ h
  exact_mod_cast (outlay_le G k).trans hb

theorem fixed_entire (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hb : budget G k ≤ Registers.constant (Fintype.card I) * (n-2).choose d)
    (hk : 0 < k) (h : compatible T G k) :
    ∃ (Y : Faces n) (e : Options n k I), Certified T G d Y e := by
  obtain ⟨N,hs,hN⟩ := Registers.program_space (Fintype.card I) hd hn (base_budget G k) hb
  apply track_entire T G hd hn hs hk (Nat.le_succ _) _ h
  exact_mod_cast (outlay_le G k).trans hN

end
end SingleSlot.Quantitative
#print axioms SingleSlot.Quantitative.track_entire
#print axioms SingleSlot.Quantitative.track_joint
#print axioms SingleSlot.Quantitative.tracks
#print axioms SingleSlot.Quantitative.fixed_entire

