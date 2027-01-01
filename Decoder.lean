module
public import Embedding
@[expose] public section

/-! A common set of extra simplices, with selected cone faces added
by removing their corresponding generators from the live set. -/
open Finset HomotopyTypes
namespace Triangular.Net
noncomputable section
variable {n k b : ℕ} {X : Type} [AddCommGroup X] {D : Net X b}

def live (D : Net X b) (n k : ℕ) (S : Set Edge) : Set (Finset (Vertex n k)) :=
  edge n k '' ((D.R : Set Edge) \ S)
def rels (D : Net X b) (n k : ℕ) : Set (Finset (Vertex n k)) := tri n k '' D.T

theorem valid (h : D.below n) {p : Edge} (hp : p ∈ D.R) : sorted n p :=
  ⟨D.edges p hp,h.1 p hp⟩
theorem valid3 (h : D.below n) {t : Tri} (ht : t ∈ D.T) : ordered n t :=
  ⟨(D.triangles _ ht).1,(D.triangles _ ht).2,h.2 t ht⟩

theorem alive (h : D.below n) {p : Edge} (hp : sorted n p) {S : Set Edge} :
    edge n k p ∈ D.live n k S ↔ p ∈ D.R ∧ p ∉ S := by
  constructor
  · rintro ⟨q,⟨hq,hn⟩,he⟩
    obtain rfl := edge_inj (valid h hq) hp he
    exact ⟨hq,hn⟩
  · exact fun he => ⟨p,he,rfl⟩

theorem live_spec (h : D.below n) {S : Set Edge} :
    ∀ F ∈ D.live n k S, ⊥ ∉ F ∧ F.card = k+2 := by
  rintro _ ⟨p,⟨hp,_⟩,rfl⟩
  exact edge_spec (valid h hp)

theorem rels_spec (h : D.below n) : IsExtra (k+2) (D.rels n k) := by
  rintro _ ⟨t,ht,rfl⟩
  exact tri_spec (valid3 h ht)

def cut (D : Net X b) (S : Set Edge) : Submodule ℤ X := Submodule.span ℤ (D.w '' S)

def label (D : Net X b) (n k : ℕ) (S : Set Edge) (F : Finset (Vertex n k)) : X ⧸ D.cut S := by
  classical
  exact if he : ∃ p ∈ D.R, edge n k p = F then (D.cut S).mkQ (D.w he.choose) else 0

theorem decode (h : D.below n) {p : Edge} (hp : sorted n p) (S : Set Edge) :
    D.label n k S (edge n k p) = (D.cut S).mkQ (D.w p) := by
  unfold label
  split_ifs with he
  · rw [edge_inj (valid h he.choose_spec.1) hp he.choose_spec.2]
  · have hn : p ∉ D.R := fun hh => he ⟨p,hh,rfl⟩
    rw [D.ok.1 p hn,map_zero]

theorem zero_off (D : Net X b) (S : Set Edge) (F : Finset (Vertex n k))
    (hf : F ∉ D.live n k S) : D.label n k S F = 0 := by
  unfold label
  split_ifs with he
  · have hs : he.choose ∈ S := by
      by_contra hn
      exact hf ⟨he.choose,⟨he.choose_spec.1,hn⟩,he.choose_spec.2⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨_,hs,rfl⟩)
  · rfl

theorem no_pad {S : Set Edge} {H : Type} [AddCommGroup H] {g : Finset (Vertex n k) → H}
    (hz : ∀ F, F ∉ D.live n k S → g F = 0) (F) (hn : ¬pad n k ⊆ F) : g F = 0 := by
  apply hz
  rintro ⟨p,_,rfl⟩
  exact hn (fun _ ha => mem_insert_of_mem (mem_insert_of_mem ha))

end
end Triangular.Net
