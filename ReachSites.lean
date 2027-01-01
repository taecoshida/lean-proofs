module
public import SplitTrial
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

def field (A : World d) : Config d := fun x => decide (x ∈ A)
@[simp] theorem lit : field A x = true ↔ x ∈ A := by simp [field]
def nearSet (A : World d) : World d := A.biUnion fun x => (nbr_finite x).toFinset
@[simp] theorem adjacent : x ∈ nearSet A ↔ ∃ y ∈ A, x ∈ nbr y := by simp [nearSet]
theorem rev (h : x ∈ nbr y) : y ∈ nbr x := by
  obtain ⟨⟨i,b⟩,rfl⟩ := h
  refine ⟨(i,!b),?_⟩
  cases b <;> simp [add_assoc,← Pi.single_add]

inductive Hit (A S : World d) : Site d → Prop
| start {x : Site d} (h : x ∈ S) : Hit A S x
| move {x y : Site d} (h : Hit A S x) (hx : x ∈ A) (hy : y ∈ nbr x) : Hit A S y

def reach (A S : World d) : World d := (S ∪ nearSet A).filter (Hit A S)

@[simp] theorem reached : x ∈ reach A S ↔ Hit A S x := by
  rw [reach,mem_filter]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  cases h with
  | start h => exact mem_union_left _ h
  | move _ ha hb => exact mem_union_right _ (adjacent.mpr ⟨_,ha,hb⟩)

theorem start : S ⊆ reach A S := fun _ h => reached.mpr (.start h)
theorem push (h : x ∈ reach A S) (ha : x ∈ A) (he : y ∈ nbr x) : y ∈ reach A S :=
  reached.mpr (.move (reached.mp h) ha he)

theorem least (h : S ⊆ B) (hc : ∀ x ∈ B, x ∈ A → ∀ y ∈ nbr x, y ∈ B) :
    reach A S ⊆ B := by
  intro x hx
  rw [reached] at hx
  induction hx with
  | start ha => exact h ha
  | move _ ha he ih => exact hc _ ih ha _ he

theorem compare (h : S ⊆ reach B F) (ha : ∀ x ∈ reach A S, x ∈ A → x ∈ B) :
    reach A S ⊆ reach B F := by
  intro x hx
  rw [reached] at hx
  induction hx with
  | start he => exact h he
  | move hg hb he ih => exact push ih (ha _ (reached.mpr hg) hb) he

theorem grow (ha : A ⊆ B) (hs : S ⊆ F) : reach A S ⊆ reach B F :=
  compare (Subset.trans hs start) fun _ _ => @ha _

theorem freeze_reach (ha : ∀ x ∈ reach A S, x ∈ A ↔ x ∈ B) :
    reach B S = reach A S := by
  apply Subset.antisymm
  · exact least start fun x hx hb _ hy => push hx ((ha x hx).mpr hb) hy
  exact compare start fun x hx => (ha x hx).mp

theorem follow (h : x ∈ reach A S) (hg : y ∈ cluster (field A) x) : y ∈ reach A S := by
  obtain ⟨k,hk⟩ := hg
  induction k generalizing y with
  | zero => exact hk.1 ▸ h
  | succ k ih =>
    obtain ⟨⟨z,hz,he⟩,_⟩ := hk
    exact push (ih hz) (lit.mp (first_open (Seeds.back ⟨_,hz⟩))) he

theorem backwards (h : y ∈ reach A S) (hB : y ∈ reach B F) (hb : y ∈ B)
    (hab : A ⊆ B) : ∃ x ∈ S, x ∈ reach B F := by
  rw [reached] at h
  induction h with
  | start hx => exact ⟨_,hx,hB⟩
  | move _ ha he ih => exact ih (push hB hb (rev he)) (hab ha)

theorem across (h : y ∈ reach A (box x s)) (hB : y ∈ reach B F) (hb : y ∈ B)
    (hab : A ⊆ B) (hs : box x s ⊆ B) : reach A (box x s) ⊆ reach B F := by
  obtain ⟨z,hz,hz'⟩ := backwards h hB hb hab
  refine compare (fun i hi => follow hz' ?_) (fun _ _ => @hab _)
  exact Seeds.connect_full (box_mem.mp hz) (box_mem.mp hi) fun _ h => lit.mpr (hs (box_mem.mpr h))

theorem crossing (h : y ∈ reach A S) (hs : S ⊆ C) (hy : y ∉ C) :
    ∃ v ∈ reach A S, v ∈ A ∧ v ∈ C ∧ ∃ w ∈ nbr v, w ∉ C := by
  rw [reached] at h
  induction h with
  | start hx => exact (hy (hs hx)).elim
  | @move v w hv ha he ih =>
    by_cases hh : v ∈ C
    · exact ⟨v,reached.mpr hv,ha,hh,w,he,hy⟩
    exact ih hh

theorem divides (h : y ∈ reach A S) (hx : y ∉ C) :
    ∃ v ∈ reach (A ∩ C) S, v ∉ C := by
  by_contra! hn
  exact hx ((least (B:=reach (A ∩ C) S) start
    (fun x he ha _ hy => push he (mem_inter.mpr ⟨ha,hn x he⟩) hy)) h |> fun hv => hn _ hv)

theorem from_path (h : x ∈ S) (hy : y ∈ cluster η x)
    (ha : ∀ v ∈ reach A S, η v = true → v ∈ A) : y ∈ reach A S := by
  obtain ⟨k,hk⟩ := hy
  induction k generalizing y with
  | zero => exact hk.1 ▸ (start h : x ∈ reach A S)
  | succ k ih =>
    obtain ⟨⟨v,hv,he⟩,_⟩ := hk
    exact push (ih hv) (ha _ (ih hv) (first_open (Seeds.back ⟨_,hv⟩))) he


end
end Shore
#print axioms Shore.across
#print axioms Shore.freeze_reach
