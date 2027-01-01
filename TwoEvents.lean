module
public import FirstFailure
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


variable (s : Selector d)

def charge (s : Selector d) (k : ℕ) (e : Fin n ↪ Site d) (i : Fin n) (a t : ℕ) : Obs n Bool Unit :=
  if active k (rad (e i)) t ∧ depth (rad (e i)) t = a then
    fun X => mark (¬linksAt s (e i) t (field e X)) else 0

theorem charge_bound (h : Layout e r) (hk : 8 ≤ k) (ho : ordinary s k p)
    (i : Fin n) (a t : ℕ) :
    E (iid n p) point (charge s k e i a t) ≤ budget d a / 2 := by
  unfold charge
  split
  next ht => rw [← ht.2]; exact ordinary_test p s h hk ht.1 ho
  rw [map_zero]
  exact div_nonneg (budget_pos _ _) (by norm_num)

theorem charge_pos (k : ℕ) (e : Fin n ↪ Site d) (i : Fin n) (a t : ℕ) (X : Cube n) :
    0 ≤ charge s k e i a t X := by
  unfold charge
  split
  · exact mark_pos _
  exact le_rfl

theorem both (k : ℕ) (a : Fin r) (i : Fin n) (X : Cube n) :
    bad s k e a i X ≤ (charge s k e i a.val a.val +
      charge s k e i a.val (rad (e i)-1-a.val)) X := by
  rw [Pi.add_apply]
  have hl := charge_pos s k e i a.val a.val X
  have hr := charge_pos s k e i a.val (rad (e i)-1-a.val) X
  by_cases hh : first (fails s k e i X) a.val
  · obtain ⟨t,ht,he,hn⟩ := hh.1
    have h₁ : bad s k e a i X = charge s k e i a.val t X := by
      simp [bad,mark,hh,charge,ht,he,hn]
    rcases classify ht he with h'|h'
    · rw [h₁,h']; exact le_add_of_nonneg_right hr
    rw [h₁,h']; exact le_add_of_nonneg_left hl
  simpa only [bad,mark,ite_eq_right hh] using add_nonneg hl hr

theorem rare (h : Layout e r) (hk : 8 ≤ k) (ho : ordinary s k p) (a : Fin r) (i : Fin n) :
    E (iid n p) point (bad s k e a i) ≤ budget d a.val := by
  refine (mono (iid n p) point (both s k a i)).trans ?_
  rw [map_add]
  exact (add_le_add (charge_bound p s h hk ho i _ _) (charge_bound p s h hk ho i _ _)).trans_eq
    (add_halves _)

#print axioms rare
end
end Links
