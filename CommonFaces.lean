module
public import SlotColumns
public import ReindexTree
@[expose] public section

/-! A single collection of optional faces realizes every submatrix
of the permanent and optional columns at once. -/
open Triangular HomotopyTypes Layers
namespace SingleSlot
noncomputable section
variable {I : Type} {n k d l : ℕ}

abbrev Faces (n : ℕ) := Set (Finset (Fin n))
abbrev Options (n k : ℕ) (I : Type) := Fin k × I → Finset (Fin n)

def filled (Y : Faces n) (e : Options n k I) (s : Fin k → I) := Y ∪ e '' picks s
def diagonalTree (Y : Faces n) (e : Options n k I) (i : I) := filled Y e (fun _ => i)

structure FamilyFrame (d : ℕ) (Y : Faces n) (e : Options n k I) : Prop where
  size : d+1 ≤ n
  skel : ∀ F : Finset (Fin n), F.card ≤ d → F ∈ Y
  inject : Function.Injective e
  outside : ∀ p, e p ∉ Y ∧ (e p).card = d+1
  trees : ∀ s, RealizesTree d (filled Y e s) (Homology (filled Y e s) d)

structure Joint (d : ℕ) (T : Type) [AddCommGroup T] (G : I → Type) [∀ i, AddCommGroup (G i)]
    (Y : Faces n) (e : Options n k I) : Prop extends FamilyFrame d Y e where
  commonH : Nonempty (Homology Y d ≃+ ((Fin k → ℤ) × T))
  targets : ∀ i, RealizesTree d (diagonalTree Y e i) (G i)

def Entire (d : ℕ) (T : Type) [AddCommGroup T] (G : I → Type) [∀ i, AddCommGroup (G i)]
    (Y : Faces n) (e : Options n k I) :=
  Joint d T G Y e ∧
  ∃ (l : ℕ) (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ),
    (∀ i j, Interlaced (a i j) (b j)) ∧
    ∀ S, Nonempty (Homology (Y ∪ e '' S) d ≃+ quotient (columns b a) (total l S))

theorem realization_offset [Fintype I] (hk : 0 < k)
    (T : Type) [AddCommGroup T] [Finite T]
    (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)] (h : compatible T G k) :
    ∃ N, ∀ d : ℕ, 2 ≤ d → ∀ n : ℕ, d+N ≤ n → ∃ (Y : Faces n) (e : Options n k I), Entire d T G Y e := by
  obtain ⟨l,b,a,hi,_,⟨com⟩,go,ht⟩ := family_presentation T G hk h
  have hr : Module.finrank ℤ (Lattice k l) = k*l+k := by
    rw [Module.finrank_pi_fintype]
    simp [K,mul_add]
  have B : Nonempty (Module.Basis (Fin (k*l+k)) ℤ (Lattice k l)) :=
    ⟨hr ▸ Module.finBasis ℤ (Lattice k l)⟩
  obtain ⟨N,hN⟩ := columns_offset B.some (by omega) (columns b a)
  refine ⟨N,fun d hd n hn => ?_⟩
  obtain ⟨Z,f,hf⟩ := hN d hd n hn
  let Y := Z ∪ f '' always k l I
  let e : Options n k I := f ∘ Sum.inr
  have eq (S : Set (Fin k × I)) : Y ∪ e '' S = Z ∪ f '' total l S := by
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
      exact (ht s).2
    have hh := hf.tree (total l (picks s)) (by rw [card_total,card_picks]) fin
    unfold quotient at hh
    rw [chosen_span,← eq] at hh
    exact hh
  refine ⟨Y,e,⟨⟨⟨hf.size,fun F hh => Or.inl (hf.full F hh),
    hf.distinct.comp Sum.inr_injective,?_,?_⟩,
    ⟨commonH.some.trans com⟩,fun i => change_group (tr _) (go i).some⟩,l,b,a,hi,H⟩⟩
  · intro p
    refine ⟨?_,(hf.unused (.inr p)).2⟩
    rintro (hz|⟨_,⟨q,rfl⟩,he⟩)
    · exact (hf.unused _).1 hz
    have : Sum.inl q = (Sum.inr p : Labels k l I) := hf.distinct he
    contradiction
  · intro s
    exact change_group (tr s) (tr s).2.2.2.2.2.2.2.1.some.symm
theorem realization [Fintype I] (hd : 2 ≤ d) (hk : 0 < k)
    (T : Type) [AddCommGroup T] [Finite T]
    (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)] (h : compatible T G k) :
    ∃ N, ∀ n : ℕ, N ≤ n → ∃ (Y : Faces n) (e : Options n k I), Entire d T G Y e := by
  obtain ⟨N,hN⟩ := realization_offset hk T G h
  exact ⟨d+N,hN d hd⟩
end
end SingleSlot
#print axioms SingleSlot.realization_offset
#print axioms SingleSlot.realization
