module
public import Cones
public import Synthesis
@[expose] public section

/-! Simultaneous simplicial realization of all subpresentations of
one finite integer matrix, in any dimension at least two. -/
open HomotopyTypes Module
namespace Triangular
noncomputable section
variable {I X : Type} [AddCommGroup X] {n d b : ℕ}

def subgroup (v : I → X) (S : Set I) := Submodule.span ℤ (v '' S)
abbrev quotient (v : I → X) (S : Set I) := X ⧸ subgroup v S

structure Model (d b : ℕ) (v : I → X) (Y : Set (Finset (Fin n))) (f : I → Finset (Fin n)) : Prop where
  size : d+1 ≤ n
  full : ∀ F, F.card ≤ d → F ∈ Y
  simplicial : IsComplex Y
  bounded : ∀ F ∈ Y, F.card ≤ d+1
  distinct : Function.Injective f
  unused : ∀ i, f i ∉ Y ∧ (f i).card = d+1
  homology : ∀ S, Nonempty (Homology (Y ∪ f '' S) d ≃+ quotient v S)
  tree : ∀ S, S.ncard = b → Finite (quotient v S) → RealizesTree d (Y ∪ f '' S) (quotient v S)

theorem model_from_net {u : I → X} (D : Net X b) (g : I → Edge) (hi : Function.Injective g)
    (he : ∀ i, g i ∈ D.R ∧ D.w (g i) = u i) (h : D.below n) (hn : 2 ≤ n) (k : ℕ) :
    Model (k+2) b u (D.space n k ∅) (Net.cone n k ∘ g) := by
  have rel (S : Set I) : D.cut (g '' S) = subgroup u S := by
    have eq : D.w ∘ g = u := funext fun i => (he i).2
    rw [Net.cut,← Set.image_comp,eq]; rfl
  have sub (S : Set I) : g '' S ⊆ D.R := by
    rintro _ ⟨i,_,rfl⟩; exact (he i).1
  refine ⟨by omega,fun _ h' => Or.inl h',complexOf_isComplex (Net.rels_spec h),
    fun _ h' => card_le (Net.rels_spec h) h',
    fun i j hh => hi (Net.cone_inj (Net.valid h (he i).1) (Net.valid h (he j).1) hh),
    fun i => Net.outside_cone h (he i).1,?_,?_⟩
  · intro S
    rw [Set.image_comp,← Net.fill h _ (sub S)]
    have := Net.homology (k:=k) h (g '' S)
    rw [rel] at this
    exact this
  · intro S hc hf
    rw [Set.image_comp,← Net.fill h _ (sub S)]
    have ht : Finite (X ⧸ D.cut (g '' S)) := by rw [rel]; exact hf
    have tree := Net.tree (k:=k) h hn _ (sub S) ((hi.injOn.ncard_image).trans hc)
    rw [rel] at tree
    exact tree

theorem columns_offset [Fintype I] (B : Basis (Fin b) ℤ X) (hb : 0 < b)
    (u : I → X) :
    ∃ N, ∀ d : ℕ, 2 ≤ d → ∀ n : ℕ, d+N ≤ n → ∃ (Y : Set (Finset (Fin n))) (f : I → Finset (Fin n)), Model d b u Y f := by
  obtain ⟨D⟩ := initial B
  obtain ⟨E,e,hi,he⟩ := D.outputs u hb
  obtain ⟨m,hm⟩ := E.bound
  refine ⟨m+1,fun d hd n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [add_comm 2 k]
  let a := n-(k+1)
  have ha : E.below a := ⟨fun p hp => (hm.1 p hp).trans_le (by unfold a; omega),
    fun t ht => (hm.2 t ht).trans_le (by unfold a; omega)⟩
  have eq : n = a+k+1 := by unfold a; omega
  have h' := model_from_net E e hi he ha (by unfold a; omega) k
  rw [eq]
  exact ⟨_,_,h'⟩
theorem column_faces [Fintype I] (hd : 2 ≤ d) (B : Basis (Fin b) ℤ X) (hb : 0 < b)
    (u : I → X) :
    ∃ N, ∀ n : ℕ, N ≤ n → ∃ (Y : Set (Finset (Fin n))) (f : I → Finset (Fin n)), Model d b u Y f := by
  obtain ⟨N,hN⟩ := columns_offset B hb u
  exact ⟨d+N,hN d hd⟩
end
end Triangular
#print axioms Triangular.columns_offset
#print axioms Triangular.column_faces
