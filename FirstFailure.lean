module
public import ShellRead
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


variable (s : Selector d)

def fails (s : Selector d) (k : ℕ) (e : Fin n ↪ Site d) (i : Fin n) (X : Cube n) (a : ℕ) :=
  ∃ t, active k (rad (e i)) t ∧ depth (rad (e i)) t = a ∧ ¬linksAt s (e i) t (field e X)

def good (s : Selector d) (k : ℕ) (e : Fin n ↪ Site d) (i : Fin n) : Obs n Bool Unit :=
  fun X => mark (¬∃ a, fails s k e i X a)

def first (f : ℕ → Prop) (a : ℕ) := f a ∧ ∀ j < a, ¬f j

def bad (s : Selector d) (k : ℕ) (e : Fin n ↪ Site d) (a : Fin r) (i : Fin n) : Obs n Bool Unit :=
  fun X => mark (first (fails s k e i X) a.val)

theorem earliest (f : ℕ → Prop) (h : ∀ j, f j → j < r) :
    1 - mark (¬ ∃ a, f a) = ∑ j : Fin r, mark (first f j.val) := by
  by_cases he : ∃ a, f a
  · let a : Fin r := ⟨Nat.find he,h _ (Nat.find_spec he)⟩
    have ha : first f a.val := ⟨Nat.find_spec he,fun _ hj => Nat.find_min he hj⟩
    rw [sum_eq_single a]
    · simp [mark,he,ha]
    · intro b _ hb
      have hl : ¬first f b.val := by
        intro hh
        rcases lt_or_gt_of_ne hb with hl|hl
        · exact ha.2 _ hl hh.1
        exact hh.2 _ hl ha.1
      exact ite_eq_right hl
    simp
  have hl (j) : ¬first f j := fun hj => he ⟨_,hj.1⟩
  simp [mark,he,hl]

theorem parts (h : Layout e r) (k : ℕ) (i : Fin n) :
    1 - good s k e i = ∑ j : Fin r, bad s k e j i := by
  funext X
  simp only [Pi.sub_apply,Pi.one_apply,good,Obs,Finset.sum_apply,bad]
  apply earliest
  rintro _ ⟨t,ht,rfl,_⟩
  have := h.bound i
  unfold depth
  unfold active at ht
  omega

theorem support (h : Layout e r) (hk : 8 ≤ k) (a : Fin r) (i j : Fin n)
    (hj : ¬j < i ∨ (¬near (e j) 0 a.val ∧ ¬near (e j) (e i) a.val)) :
    blind j (bad s k e a i) := by
  intro X b
  have he (u : ℕ) (hu : u ≤ a.val) :
      fails s k e i (change X j b) u ↔ fails s k e i X u := by
    refine exists_congr fun t => and_congr_right fun ht => and_congr_right fun ht' => ?_
    exact not_congr (earlier_test s h hk ht (ht'.trans_le hu) hj X b)
  apply congrArg mark
  exact propext (and_congr (he _ le_rfl)
    (forall_congr' fun u => forall_congr' fun hu => not_congr (he u hu.le)))

theorem success {i : Fin n} {X : Cube n} (h : good s k e i X = 1) (ht : active k (rad (e i)) t) :
    linksAt s (e i) t (field e X) := by
  by_contra hn
  have hb : ∃ a, fails s k e i X a := ⟨_,t,ht,rfl,hn⟩
  simp [good,mark,hb] at h

#print axioms parts
#print axioms support
end
end Links
