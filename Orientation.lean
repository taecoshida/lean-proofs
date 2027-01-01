module
public import Embedding
@[expose] public section

/-! Only the first three terms of the boundary can survive.
Their signs are +, −, + in every dimension. -/
open Finset HomotopyTypes
namespace Triangular
variable {n k : ℕ} {H : Type} [AddCommGroup H]

theorem larger (i : ℕ) : ((pad n k).filter (· < v n k i)) = ∅ := by
  exact filter_eq_empty_iff.mpr fun _ h => (vle h).not_gt

theorem orientation (g : Finset (Vertex n k) → H)
    (hz : ∀ F, ¬pad n k ⊆ F → g F = 0) {t : Tri} (h : ordered n t) :
    facetSum g (tri n k t) = 0 ↔ law (fun p => g (edge n k p)) t := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨hab,hbc,hc⟩ := h
  let x := v n k a
  let y := v n k b
  let z := v n k c
  have h₁ : x < y := vlt hab (hbc.trans hc)
  have h₂ : y < z := vlt hbc hc
  have h₃ := h₁.trans h₂
  let P := pad n k
  have hx : x ∉ P := outside
  have hy : y ∉ P := outside
  have hh : z ∉ P := outside
  let U := insert x (insert y (insert z P))
  have rest : ∑ w ∈ P, incidence w (U.erase w) • g (U.erase w) = 0 := by
    apply sum_eq_zero
    intro w hw
    rw [hz _ (fun sub => notMem_erase _ _ (sub hw)),smul_zero]
  have ex : U.erase x = insert y (insert z P) := erase_insert (by simp [h₁.ne,h₃.ne,hx])
  have ey : U.erase y = insert x (insert z P) := by
    rw [show U = insert y (insert x (insert z P)) from insert_comm _ _ _]
    exact erase_insert (by simp [h₁.ne',h₂.ne,hy])
  have ez : U.erase z = insert x (insert y P) := by
    have : U = insert z (insert x (insert y P)) := by
      ext; simp [U]; tauto
    rw [this]
    exact erase_insert (by simp [h₃.ne',h₂.ne',hh])
  have fx : P.filter (· < x) = ∅ := larger _
  have fy : P.filter (· < y) = ∅ := larger _
  have fz : P.filter (· < z) = ∅ := larger _
  change (∑ w ∈ insert x (insert y (insert z P)), incidence w (U.erase w) • g (U.erase w)) = 0 ↔
    g (insert x (insert z P)) = g (insert x (insert y P)) + g (insert y (insert z P))
  rw [sum_insert (by simp [hx,h₁.ne,h₃.ne]),sum_insert (by simp [hy,h₂.ne]),sum_insert hh,
    rest,ex,ey,ez]
  simp [incidence,filter_insert,h₁,h₂,h₃,h₁.not_gt,h₂.not_gt,h₃.not_gt,fx,fy,fz,h₁.ne]
  constructor <;> intro he <;> linear_combination (norm := abel) -he

end Triangular
#print axioms Triangular.orientation
