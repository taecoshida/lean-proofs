module
public import Vanishing
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section

/-! Order the unpinned sites in a cube by ℓ¹ distance to the origin.
Every site can be entered from a strictly earlier one, or the pin. -/
open PinnedSource Finset
namespace Ordered
noncomputable section
variable {d n r : ℕ}
def freeBox (d r : ℕ) := {x : Site d | x ≠ 0 ∧ ∀ j, (x j).natAbs ≤ r}
def dist1 (x : Site d) := ∑ j, (x j).natAbs

theorem finiteBox (d r : ℕ) : (freeBox d r).Finite := by
  refine (Set.Finite.pi (t:=fun _ : Fin d => Set.Icc (-(r:ℤ)) (r:ℤ))
    (fun _ => Set.finite_Icc _ _)).subset ?_
  intro x hx i _
  have := hx.2 i
  change -(r:ℤ) ≤ x i ∧ x i ≤ (r:ℤ)
  omega

theorem preceding (x : Site d) (h : x ∈ freeBox d r) :
    0 ∈ ({y | x ∈ nbr y} : Set (Site d)) ∨
    ∃ y ∈ freeBox d r, dist1 y < dist1 x ∧ x ∈ nbr y := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hh
    exact h.1 (funext hh)
  let b := decide (0 < x i)
  let s : Site d := Pi.single i (if b then 1 else -1)
  let y := x-s
  have hn : x ∈ nbr y := ⟨(i,b),sub_add_cancel x s⟩
  by_cases hz : y = 0
  · rw [hz] at hn; exact Or.inl hn
  have hl : (y i).natAbs < (x i).natAbs := by
    simp only [y,s,b,Pi.sub_apply,Pi.single_eq_same,decide_eq_true_eq]
    split <;> omega
  have he (j) (hj : j ≠ i) : y j = x j := by
    simp only [y,s,Pi.sub_apply,Pi.single_eq_of_ne hj,sub_zero]
  refine Or.inr ⟨y,⟨hz,?_⟩,?_,hn⟩
  · intro j
    by_cases hj : j = i
    · subst j; exact hl.le.trans (h.2 _)
    rw [he j hj]; exact h.2 _
  unfold dist1
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => (x j).natAbs) (mem_univ i)]
  exact Nat.add_lt_add_of_lt_of_le hl (le_of_eq (sum_congr rfl fun j hj =>
    congrArg Int.natAbs (he j (mem_erase.mp hj).1)))

def connectedOrder (e : Fin n ↪ Site d) :=
  (∀ i, e i ≠ 0) ∧ ∀ i, e i ∈ nbr 0 ∨ ∃ j, j < i ∧ e i ∈ nbr (e j)

def m (d r : ℕ) := (freeBox d r).ncard

theorem ordering (d r : ℕ) :
    ∃ e : Fin (m d r) ↪ Site d, Set.range e = freeBox d r ∧ connectedOrder e := by
  let : Fintype (freeBox d r) := (finiteBox d r).fintype
  have hm : Fintype.card (freeBox d r) = m d r := by rw [m,Set.ncard_eq_toFinset_card',Set.toFinset_card]
  let a := (Fintype.equivFinOfCardEq hm).symm
  let w := fun i => dist1 (a i).val
  let z := (Tuple.sort w).trans a
  let e : Fin (m d r) ↪ Site d := z.toEmbedding.trans (Function.Embedding.subtype _)
  have hr : Set.range e = freeBox d r := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact (z i).property
    intro hx
    obtain ⟨i,hi⟩ := z.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have hs : Monotone (fun i => dist1 (e i)) := Tuple.monotone_sort w
  refine ⟨e,hr,fun i => (z i).property.1,fun i => ?_⟩
  rcases preceding (e i) (z i).property with h|⟨y,hy,hl,hn⟩
  · exact Or.inl h
  rw [← hr] at hy
  obtain ⟨j,rfl⟩ := hy
  exact Or.inr ⟨j,lt_of_not_ge fun hij => hl.not_ge (hs hij),hn⟩
end
end Ordered
#print axioms Ordered.ordering
