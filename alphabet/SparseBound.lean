import MoreSymbols
import D16Threshold

/-! Theorem 9 including its uniform dimension bound over all alphabets,
integral generators, and the actual cokernel of the transposed incidence matrix. -/
namespace GQ.Alphabet
open Pres
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable {q R V : ℕ}

theorem sparse_bound (hq : 3 ≤ q) (a : Fin R → Fin V → ℤ) :
    ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ) (read : Fin V → Pres.Cell M),
      D ≤ Nat.clog 2 (1 + V + Coeff.matrixCost a) +
        2 * Nat.clog 2 (1 + R + Coeff.matrixCost a) + 6 ∧
      Function.Injective read ∧ Faithful a M read ∧
      (∃ E : Presented (matrixRel a) ≃+ Presented (maskRel M),
        ∀ j, E (gen _ j) = gen _ (read j)) ∧
      (∃ E : RowQuotient a ≃+ RowQuotient (incidence M),
        ∀ j, E (unitClass a j) = unitClass (incidence M) (read j)) ∧
      Nonempty (TransposeCoker a ≃+ TransposeCoker (incidence M)) := by
  obtain ⟨D,m,p,hd,hp,H⟩ := ternary_sparse_dimension a
  let M := pad hq m
  let u := place hq m ∘ p
  have K : Faithful a M u := transfer hq m p H
  obtain ⟨E,hE⟩ := presented a M u K
  let F := ((matrixToSpan a).symm.trans E).trans (maskToSpan M)
  refine ⟨D,M,u,hd,(injective hq m).comp hp,K,⟨E,hE⟩,⟨F,?_⟩,?_⟩
  · intro j
    have hj : (matrixToSpan a).symm (unitClass a j) = gen _ j :=
      (matrixToSpan a).symm_apply_eq.mpr (toSpan_gen _ _ (coords_matrix a) j).symm
    simp only [F,AddEquiv.trans_apply,hj,hE]
    exact toSpan_gen _ _ (coords_mask M) _
  · unfold TransposeCoker
    rw [transpose_range,transpose_range]
    exact ⟨F⟩

def boundedUniversal (q : ℕ) := ∀ (R V : ℕ) (a : Fin R → Fin V → ℤ),
    ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ) (read : Fin V → Pres.Cell M),
      D ≤ Nat.clog 2 (1 + V + Coeff.matrixCost a) +
        2 * Nat.clog 2 (1 + R + Coeff.matrixCost a) + 6 ∧
      Function.Injective read ∧ Faithful a M read ∧
      ∃ E : Presented (matrixRel a) ≃+ Presented (maskRel M),
        ∀ j, E (gen _ j) = gen _ (read j)

theorem theorem_nine (hq : 2 ≤ q) : boundedUniversal q ↔ 3 ≤ q := by
  constructor
  · intro H
    apply (alphabet_threshold hq).mp
    intro r v a
    obtain ⟨D,M,p,_,h⟩ := H r v a
    exact ⟨D,M,p,h⟩
  · intro hu r v a
    obtain ⟨D,M,p,hd,hi,hf,he,_⟩ := sparse_bound hu a
    exact ⟨D,M,p,hd,hi,hf,he⟩

theorem binary_both (D : ℕ) :
    Subsingleton (TransposeCoker (incidence (fun _ : Grid 2 (Fin D) => (0:ℤ)))) ∧
    Nonempty (TransposeCoker (incidence (fun _ : Grid 2 (Fin D) => (1:ℤ))) ≃+ ℤ) := by
  have z := binary_coker_classification (fun _ : Grid 2 (Fin D) => (0:ℤ))
  have u := binary_coker_classification (fun _ : Grid 2 (Fin D) => (1:ℤ))
  exact ⟨(z.resolve_left (fun h => h.1 (fun _ => 0) rfl)).2,
    (u.resolve_right (by rintro ⟨⟨_,h⟩,_⟩; exact one_ne_zero h)).2⟩
end GQ.Alphabet
#print axioms GQ.Alphabet.sparse_bound
#print axioms GQ.Alphabet.theorem_nine
#print axioms GQ.Alphabet.binary_both
#print axioms GQ.fg_iff_incidence_D16
#print axioms GQ.binary_coker_classification
#print axioms GQ.ternary_separation
