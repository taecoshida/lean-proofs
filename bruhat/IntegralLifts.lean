import Rotor
import ModThree
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


theorem D_lift (i : Fin 4) : Lift (RdG i) (D i) := by
  have h : diag i = cv (diagZ i) := funext (diag_eq_cast i)
  change Lift (rot (diag i) (diag_ne i)) (pure (diagZ i))
  simp only [h]
  exact rotation _ _

theorem D_sq (i : Fin 4) : D i * D i = (-3:R) • (1:Mat) := by
  have h : ∀ i, diagZ i ⬝ᵥ diagZ i = 3 := by decide +kernel
  rw [D,square,h]
  norm_num

abbrev Tag := Fin 3 × Fin 3
def axis (p : Tag) : Z := fun i => (axO p i).num

theorem axis_lift (p : Tag) : Lift (invO p) (pure (axis p)) ∧ IsUnit (pure (axis p)).det := by
  have h : ∀ p, axO p = cv (axis p) := by decide +kernel
  have hn : ∀ p, axis p ⬝ᵥ axis p = 1 ∨ axis p ⬝ᵥ axis p = 2 := by decide +kernel
  constructor
  · change Lift (rot (axO p) (axO_ne p)) _
    simp only [h p]; exact rotation _ _
  rw [pure_det,unit_iff,map_intCast]
  rcases hn p with he|he <;> rw [he] <;> decide

set_option maxHeartbeats 4000000 in
theorem octa_lift {g : SO3} (h : g ∈ Octa) : ∃ U : Mat, Lift g U ∧ IsUnit U.det := by
  have h₂ : ∀ A ∈ OList, ∃ i j : Tag, A = rotM (axO i) * rotM (axO j) := by decide +kernel
  obtain ⟨i,j,he⟩ := h₂ g.val ((mem_Octa_iff g).mp h)
  have hg : g = invO i * invO j := Subtype.ext he
  let t : Gam := ⟨invO j,Octa_le_Gam (tableO.mem j).1⟩
  rw [hg]
  refine ⟨_,compose (h:=t) (axis_lift i).1 (axis_lift j).1,?_⟩
  rw [det_mul]
  exact (axis_lift i).2.mul (axis_lift j).2

theorem all_lift (g : Gam) : ∃ A : Mat, Lift g A := by
  induction g using WellFounded.induction (measure ht).wf with
  | h g ih =>
    cases he : ht g with
    | zero =>
      obtain ⟨A,hA,_⟩ := octa_lift ((ht_eq_zero_iff _).mp he)
      exact ⟨A,hA⟩
    | succ k =>
      obtain ⟨i,hi,_⟩ := height_claim g k he
      obtain ⟨A,hA⟩ := ih (g * RdG i) (show ht (g * RdG i) < ht g by omega)
      have hl := times hA (D_lift i)
      rw [mul_assoc,RdG_sq,mul_one] at hl
      exact ⟨_,hl⟩

#print axioms D_lift
#print axioms octa_lift
#print axioms all_lift
end
end KSProbe.BT
