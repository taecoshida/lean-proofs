import PHYSICS_NOGO_C01_LEAN_R2_MAIN
import MatrixColoring

/-! Remark 8.7. At most one white projection in every orthogonal family,
exactly one in each resolution of the identity. -/
open Matrix
namespace KSProbe.Proj

theorem projection_coloring : Coloring := of_group isKS_Gam

theorem projection_explicit :
    ∃ c : Matrix (Fin 3) (Fin 3) Z6 → Fin 2, c 0 = 0 ∧ c 1 = 1 ∧
    ∀ (ι : Type) (s : Finset ι) (A : ι → Matrix (Fin 3) (Fin 3) Z6),
    (∀ i ∈ s, (A i)ᵀ = A i ∧ A i * A i = A i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i * A j = 0) →
    ((∑ i ∈ s, (c (A i)).val) = (c (∑ i ∈ s, A i)).val) ∧
    (∑ i ∈ s, (c (A i)).val) ≤ 1 ∧
    ((∑ i ∈ s, A i) = 1 → (∑ i ∈ s, (c (A i)).val) = 1) := projection_coloring

end KSProbe.Proj
#print axioms KSProbe.Proj.projection_coloring
#print axioms KSProbe.Proj.projection_explicit
