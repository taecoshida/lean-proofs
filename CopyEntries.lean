module
public import CopyRows
@[expose] public section

open Finset HomotopyTypes Kalai Nibble.Blocks
open scoped Classical
namespace Assembly
noncomputable section
variable {m d k : ℕ}


theorem diagonal (S : Level m k) (r : R k d) (c : C k d) :
    A _ d (embedR S r) (embedC S c) = A _ d r c := by
  change boundary (cell (c.val.map (emb S).toEmbedding)) (r.val.map (emb S).toEmbedding) =
    boundary (cell c.val) r.val
  rw [boundary_cell_apply,boundary_cell_apply,sum_map]
  apply sum_congr rfl
  intro i _
  rw [← map_erase]
  have he : (r.val.map (emb S).toEmbedding).filter (· < (emb S).toEmbedding i) =
      (r.val.filter (· < i)).map (emb S).toEmbedding := by
    rw [filter_map]
    congr 1
    exact filter_congr (fun j _ => (emb S).lt_iff_lt)
  simp only [(map_injective _).eq_iff,incidence]
  rw [he,card_map]

theorem supported {S : Level m k} {r : R m d} {c : C k d}
    (h : A _ d r (embedC S c) ≠ 0) : ∃ p, embedR S p = r := by
  change boundary (cell (c.val.map (emb S).toEmbedding)) r.val ≠ 0 at h
  rw [boundary_cell_apply,sum_map] at h
  obtain ⟨i,hi,hx⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [← map_erase] at hx
  have he : (c.val.erase i).map (emb S).toEmbedding = r.val := by
    by_contra hn
    exact hx (ite_eq_right hn)
  refine ⟨⟨c.val.erase i,row_iff.mpr ⟨?_,?_⟩⟩,Subtype.ext he⟩
  · intro hh
    apply root_missing r
    rw [← he]
    exact mem_map.mpr ⟨_,hh,emb_bot S⟩
  rw [card_erase_of_mem hi,col_iff.mp c.property,Nat.succ_sub_one]

variable {P : Finset (Level m k)}
abbrev Other (P : Finset (Level m k)) (d : ℕ) :=
  {r : R m d // r ∉ Set.range (place (P:=P))}
abbrev Index (P : Finset (Level m k)) (d : ℕ) := (R k d × ↥P) ⊕ Other P d

def number (hp : Separated d P) : Index P d ≃ R m d :=
  ((Equiv.ofInjective _ (place_inj hp)).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (fun r => r ∈ Set.range (place (P:=P))))

@[simp] theorem inBlock (hp : Separated d P) (r : R k d) (i : ↥P) :
    number hp (.inl (r,i)) = embedR i.val r := rfl
@[simp] theorem outBlock (hp : Separated d P) (r : Other P d) :
    number hp (.inr r) = r.val := rfl

theorem cross (hp : Separated d P) (r : R k d) {i j : ↥P} (hne : i ≠ j) (c : C k d) :
    A _ d (embedR i.val r) (embedC j.val c) = 0 := by
  by_contra h
  obtain ⟨p,he⟩ := supported h
  exact hne (congrArg Prod.snd (place_inj hp (a₁:=(r,i)) (a₂:=(p,j)) he.symm))

theorem outside (r : Other P d) (i : ↥P) (c : C k d) :
    A _ d r.val (embedC i.val c) = 0 := by
  by_contra h
  obtain ⟨p,he⟩ := supported h
  exact r.property ⟨(p,i),he⟩
#print axioms diagonal
#print axioms supported
end
end Assembly
