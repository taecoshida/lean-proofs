module
public import Elimination
@[expose] public section

/-! The optional faces are literal cones. Distinct output labels give
distinct faces outside the common complex. -/
open Finset HomotopyTypes
namespace Triangular.Net
noncomputable section
variable {n k b : ℕ} {X : Type} [AddCommGroup X] {D : Net X b}

def cone (n k : ℕ) (p : Edge) : Finset (Vertex n k) := insert ⊥ (edge n k p)

theorem cone_inj {p q : Edge} (hp : sorted n p) (hq : sorted n q)
    (he : cone n k p = cone n k q) : p = q :=
  edge_inj hp hq (Blocks.Setup.cone_inj (edge_spec hp).1 (edge_spec hq).1 he)

theorem outside_cone (h : D.below n) {p : Edge} (hp : p ∈ D.R) :
    cone n k p ∉ D.space n k ∅ ∧ (cone n k p).card = k+2+1 := by
  have he := edge_spec (k:=k) (valid h hp)
  have hc : (cone n k p).card = k+2+1 := by rw [cone,card_insert_of_notMem he.1,he.2]
  refine ⟨?_,hc⟩
  rintro (hs|⟨q,hq,_,hn,eq⟩|ht)
  · omega
  · apply hn
    rw [← Blocks.Setup.cone_inj he.1 hq eq]
    exact ⟨p,⟨hp,Set.notMem_empty _⟩,rfl⟩
  · exact (rels_spec h _ ht).2 (mem_insert_self _ _)

theorem fill (h : D.below n) (S : Set Edge) (hs : S ⊆ D.R) :
    D.space n k S = D.space n k ∅ ∪ cone n k '' S := by
  ext F
  constructor
  · rintro (h₁|⟨q,hq,hc,hn,rfl⟩|h₁)
    · exact Or.inl (Or.inl h₁)
    · by_cases he : q ∈ D.live n k ∅
      · obtain ⟨p,⟨hp,_⟩,rfl⟩ := he
        have hm : p ∈ S := by by_contra hh; exact hn ⟨p,⟨hp,hh⟩,rfl⟩
        exact Or.inr ⟨p,hm,rfl⟩
      exact Or.inl (Or.inr (Or.inl ⟨q,hq,hc,he,rfl⟩))
    · exact Or.inl (Or.inr (Or.inr h₁))
  · rintro ((h₁|⟨q,hq,hc,hn,rfl⟩|h₁)|⟨p,hp,rfl⟩)
    · exact Or.inl h₁
    · refine Or.inr (Or.inl ⟨q,hq,hc,?_,rfl⟩)
      rintro ⟨p,⟨hp,_⟩,rfl⟩
      exact hn ⟨p,⟨hp,Set.notMem_empty _⟩,rfl⟩
    · exact Or.inr (Or.inr h₁)
    have hv := valid h (hs hp)
    exact Or.inr (Or.inl ⟨_,(edge_spec hv).1,(edge_spec hv).2,
      fun hh => ((alive h hv).mp hh).2 hp,rfl⟩)

end
end Triangular.Net
#print axioms Triangular.Net.fill
