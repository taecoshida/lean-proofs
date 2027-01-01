module
public import VarianceLift
@[expose] public section

open Finset Ordered PinnedSource BoxTransfer
open scoped Classical
namespace Density
noncomputable section
variable {d n r : ℕ} {p q u : unitInterval}

variable (e : Fin n ↪ Site d) (i : Fin n)

theorem grant_le (y x : Bits n) :
    grant e i (x,()) ≤ grant e i (overlay y x,()) := by
  have hc (z : Site d) : closedAt {0} (e i) (field e (x,())) z = true →
      closedAt {0} (e i) (field e (overlay y x,())) z = true := by
    by_cases hz : z = e i
    · simp [hz,closedAt]
    simp only [closedAt,Function.update_of_ne hz,pin]
    split
    · simp
    by_cases hh : ∃ j, e j = z
    · obtain ⟨j,rfl⟩ := hh
      simp [field_at,overlay]
      exact Or.inl
    simp [field,hh]
  have imp : allowed {0} (e i) (field e (x,())) →
      allowed {0} (e i) (field e (overlay y x,())) := by
    rintro ⟨a,ha,z,hz,h⟩
    exact ⟨a,ha,z,Links.enlarge hc _ hz,h⟩
  unfold grant permission
  split_ifs <;> norm_num
  tauto

def action (f : Fn n) (x : Bits n) :=
  grant e i (x,()) * (f (Function.update x i true) - f (Function.update x i false))^2

theorem action_blind (f : Fn n) (x : Bits n) (b : Bool) :
    action e i f (Function.update x i b) = action e i f x := by
  have he : grant e i (Function.update x i b,()) = grant e i (x,()) :=
    Ordered.independent _ _ (x,()) b
  simp only [action,he,Function.update_idem]

theorem change_first (x y : Bits n) (b : Bool) :
    overlay y (Function.update x i b) = Function.update (overlay y x) i (b || y i) := by
  funext j
  by_cases h : j = i <;> simp [overlay,h]

theorem change_second (x y : Bits n) (b : Bool) :
    overlay (Function.update y i b) x = Function.update (overlay y x) i (x i || b) := by
  funext j
  by_cases h : j = i <;> simp [overlay,h]

theorem action_le (f : Fn n) (x y : Bits n) :
    action e i (forced f y) x ≤ if y i then 0 else action e i f (overlay y x) := by
  cases he : y i
  · simp only [action,forced,change_first,he,Bool.or_false,Bool.false_eq_true,ite_false]
    exact mul_le_mul_of_nonneg_right (grant_le e i y x) (sq_nonneg _)
  simp [action,forced,change_first,he]

theorem omit_one (q : unitInterval) (f : Fn n)
    (h : ∀ y, f (Function.update y i false) = f y) :
    mu q (fun y => if y i then 0 else f y) = (1-(q:ℝ)) * mu q f := by
  rw [← scale]
  unfold mu
  rw [← station (iid n q) point i]
  congr 1
  funext x
  simp [binary_avg,change,h]

end
end Density
#print axioms Density.action_le
