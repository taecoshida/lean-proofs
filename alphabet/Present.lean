import D14SmithMask
/-! A single readout on a single mask controls the integral presentation. -/
namespace GQ.Alphabet
open Pres
variable {p q R V D : ℕ} (a : Fin R → Fin V → ℤ)
  (M : Grid p (Fin D) → ℤ) (read : Fin V → Cell M)

def Faithful := ∀ (G : Type) [AddCommGroup G] (x : Fin V → G),
    ((∀ i, ∑ j, a i j • x j = 0) ↔
    ∃! g : Grid p (Fin D) → G, (Lines g ∧ Q4.Supported M g) ∧
      (fun j => g (read j).val) = x) ∧
    (∀ g : Grid p (Fin D) → G, Lines g → Q4.Supported M g →
      (fun j => g (read j).val) = x → ∀ i, ∑ j, a i j • x j = 0)

theorem presented (h : Faithful a M read) :
    ∃ E : Presented (matrixRel a) ≃+ Presented (maskRel M),
      ∀ j, E (gen _ j) = gen _ (read j) := by
  obtain ⟨u,hu⟩ := equiv_of_read (matrixRel a) (gridRel M) (fun j => (read j).val) (by
    intro S _
    simp only [sol_matrix,sol_grid,Function.comp_def]
    constructor
    · intro x
      constructor
      · exact fun hx => ((h S x).1.mp hx).exists
      · rintro ⟨g,⟨hl,hs⟩,he⟩
        exact (h S x).2 g hl hs he
    · intro g w hg hw e
      have k := h S (fun j => w (read j).val)
      exact (k.1.mp (k.2 w hw.1 hw.2 rfl)).unique ⟨hg,e⟩ ⟨hw,rfl⟩)
  obtain ⟨v,hv⟩ := remove_zero M
  refine ⟨u.trans v.symm,fun j => ?_⟩
  apply v.injective
  rw [AddEquiv.trans_apply,AddEquiv.apply_symm_apply,hu,hv]
end GQ.Alphabet
#print axioms GQ.Alphabet.presented
