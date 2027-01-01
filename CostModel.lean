module
public import TreeColumns
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]


theorem tors_equiv {B D : Type} [AddCommGroup B] [AddCommGroup D]
    (e : B ≃ₗ[ℤ] D) : Nonempty (tors B ≃+ tors D) := by
  refine ⟨(LinearEquiv.ofBijective (torMap e.toLinearMap)
    ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)),?_⟩).toAddEquiv⟩
  intro y
  exact ⟨torMap e.symm.toLinearMap y,Subtype.ext (e.apply_symm_apply y.val)⟩

def Good (q : Bool) (c : J → C m d) (G : Type) [AddCommGroup G] : Prop :=
  if q then LinearIndependent ℤ (coords c) ∧ Nonempty (cok c ≃+ G)
  else Nonempty (tors (cok c) ≃+ G)

def Has (q : Bool) (d m : ℕ) (G : Type) [AddCommGroup G] :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (c : J → C m d), Good q c G

theorem has_congr {B : Type} [AddCommGroup B] (e : G ≃+ B) (h : Has q d m G) :
    Has q d m B := by
  obtain ⟨J,hJ,hn,c,hc⟩ := h
  refine ⟨J,hJ,hn,c,?_⟩
  cases q
  · obtain ⟨a⟩ := (show Nonempty (tors (cok c) ≃+ G) from hc)
    exact ⟨a.trans e⟩
  obtain ⟨h,⟨a⟩⟩ := (show LinearIndependent ℤ (coords c) ∧ Nonempty (cok c ≃+ G) from hc)
  exact ⟨h,⟨a.trans e⟩⟩

theorem from_faces (ht : if q then treeAt d G (m+1) else admits d G (m+1)) :
    Has q d m G := by
  have hb {T : Set (Finset (Fin (m+1)))} (h : onVertices d T) :
      Nonempty (Faces T d) := by
    obtain ⟨F,hF,hc⟩ := h.2.2.2
    exact ⟨⟨F,hF,hc⟩⟩
  cases q
  · obtain ⟨T,h,⟨e⟩⟩ := (show admits d G (m+1) from ht)
    obtain ⟨f⟩ := tor_eq h.1 d
    obtain ⟨a⟩ := col_eq T d
    obtain ⟨g⟩ := tors_equiv a
    exact ⟨_,inferInstance,hb h,cols T d,⟨g.symm.trans (f.symm.toAddEquiv.trans e)⟩⟩
  obtain ⟨T,h,hf,hr,⟨e⟩⟩ := (show treeAt d G (m+1) from ht)
  obtain ⟨f⟩ := full_eq hf
  obtain ⟨a⟩ := col_eq T d
  exact ⟨_,inferInstance,hb h,cols T d,independent h hr,⟨(f.trans a).symm.toAddEquiv.trans e⟩⟩

theorem cost_le [Finite G] (hd : 1 ≤ d) (h : Has q d m G) :
    cost q d G ≤ m+1 := by
  obtain ⟨J,hJ,hn,c,hc⟩ := h
  have ho := on_set c hd
  obtain ⟨f⟩ := quotient_eq c
  cases q
  · obtain ⟨e⟩ := (show Nonempty (tors (cok c) ≃+ G) from hc)
    obtain ⟨a⟩ := tors_equiv f
    exact Nat.sInf_le (s:={n | admits d G n}) (show admits d G (m+1) from
      ⟨shape c,ho,⟨a.trans e⟩⟩)
  obtain ⟨hi,⟨e⟩⟩ := (show LinearIndependent ℤ (coords c) ∧ Nonempty (cok c ≃+ G) from hc)
  have hf := Finite.of_injective e e.injective
  exact Nat.sInf_le (s:={n | treeAt d G n}) (show treeAt d G (m+1) from
    ⟨shape c,ho,fun _ h => Or.inl h,rational c hi hf,⟨f.toAddEquiv.trans e⟩⟩)

theorem at_cost [Finite G] [Nontrivial G] (q : Bool) (hd : 2 ≤ d) :
    d+1 ≤ cost q d G ∧ Has q d (cost q d G - 1) G ∧ admits d G (cost q d G) := by
  obtain ⟨ho,ht,_⟩ := minima G hd
  have ha : admits d G (cost q d G) := by cases q; exact ho; exact tree_admits G ht
  have he := (vertex_lower_aux G ha).1
  refine ⟨he,from_faces ?_,ha⟩
  rw [Nat.sub_add_cancel (by omega)]
  cases q; exact ho; exact ht

#print axioms from_faces
#print axioms cost_le
#print axioms at_cost
end
end PowerPack
