module
public import CubeIndex
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


structure Layout (e : Fin n ↪ Site d) (r : ℕ) : Prop where
  covers : Set.range e = freeBox d r
  order : connectedOrder e
  sorted : Monotone (fun i => rad (e i))

theorem Layout.bound (h : Layout e r) (i) : rad (e i) ≤ r :=
  radius_le.mpr (show e i ∈ freeBox d r by rw [← h.covers];exact ⟨i,rfl⟩).2

theorem ranked (d r : ℕ) : ∃ e : Fin (m d r) ↪ Site d, Layout e r := by
  let : Fintype (freeBox d r) := (finiteBox d r).fintype
  have hm : Fintype.card (freeBox d r) = m d r := by rw [m,Set.ncard_eq_toFinset_card',Set.toFinset_card]
  let a := (Fintype.equivFinOfCardEq hm).symm
  let L := d*r+1
  let w := fun i => rad (a i).val * L + dist1 (a i).val
  let z := (Tuple.sort w).trans a
  let e : Fin (m d r) ↪ Site d := z.toEmbedding.trans (Function.Embedding.subtype _)
  have hr : Set.range e = freeBox d r := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact (z i).property
    intro hx
    obtain ⟨i,hi⟩ := z.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have hs : Monotone (fun i => rad (e i) * L + dist1 (e i)) := Tuple.monotone_sort w
  have h₁ (i) : dist1 (e i) < L := by
    have hu : dist1 (e i) ≤ ∑ _ : Fin d, r := sum_le_sum fun j _ => (z i).property.2 j
    simpa [L,Nat.lt_succ_iff] using hu
  refine ⟨e,hr,⟨fun i => (z i).property.1, fun i => ?_⟩,?_⟩
  · have hx : e i ∈ freeBox d (rad (e i)) := ⟨(z i).property.1,coord _⟩
    rcases preceding _ hx with h|⟨y,hy,hl,hn⟩
    · exact Or.inl h
    have hle := radius_le.mpr hy.2
    have hy' : y ∈ freeBox d r :=
      ⟨hy.1, fun j => (hy.2 j).trans (radius_le.mpr (z i).property.2)⟩
    rw [← hr] at hy'
    obtain ⟨j,rfl⟩ := hy'
    exact Or.inr ⟨j,lt_of_not_ge fun hij =>
      (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right L hle) hl).not_ge (hs hij),hn⟩
  intro i j hij
  change rad (e i) ≤ rad (e j)
  by_contra! h
  have hh := Nat.mul_le_mul_right L h
  rw [Nat.succ_mul] at hh
  have hh' : rad (e i)*L + dist1 (e i) ≤ rad (e j)*L + dist1 (e j) := hs hij
  have := h₁ j
  omega

theorem early (h : Layout e r) (i : Fin n) (hi : rad (e i) ≤ 2*k) :
    i.val < min (volume d k) n := by
  have hb : (Iic i).card ≤ volume d k := by
    rw [volume,show 4*k = 2*(2*k) by omega]
    exact capacity (x:=0) e fun j hj => zero_center.mpr ((h.sorted (mem_Iic.mp hj)).trans hi)
  rw [Fin.card_Iic] at hb
  omega

#print axioms ranked
#print axioms early
end
end Links
