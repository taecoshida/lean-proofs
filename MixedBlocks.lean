module
public import CostModel
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]

variable {I : Type} {n : I → ℕ} {S : ∀ i, Level m (n i)} {B : I → Type}


def Apart (d : ℕ) (S : ∀ i, Level m (n i)) :=
  ∀ i j, i ≠ j → ((S i).val ∩ (S j).val).card < d

def loc (S : ∀ i, Level m (n i)) (v : Σ i, R (n i) d) : R m d :=
  embedR (S v.1) v.2

theorem loc_inj (hs : Apart d S) : Function.Injective (loc (d:=d) S) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ he
  change embedR (S i) r = embedR (S j) s at he
  have hij : i = j := by
    by_contra hn
    have hle := inside (S i) r
    rw [he] at hle
    have hl := card_le_card (subset_inter hle (inside (S j) s))
    rw [row_size,← map_inter,card_map] at hl
    exact (hs i j hn).not_ge hl
  subst j
  have h : r = s := Subtype.ext (map_injective _ (congrArg Subtype.val he))
  rw [h]

abbrev FreeRow (d : ℕ) (S : ∀ i, Level m (n i)) :=
  {r : R m d // r ∉ Set.range (loc S)}
abbrev Combined (d : ℕ) (S : ∀ i, Level m (n i)) (B : I → Type) :=
  (Σ i, B i) ⊕ FreeRow d S

def combine (S : ∀ i, Level m (n i)) (c : ∀ i, B i → C (n i) d) :
    Combined d S B → C m d
  | .inl ⟨i,j⟩ => embedC (S i) (c i j)
  | .inr r => rootCol r.val

variable (hs : Apart d S) (c : ∀ i, B i → C (n i) d)

include hs in
theorem off {i j : I} (hne : i ≠ j) (r : R (n i) d) (b : B j) :
    coords (combine S c) (.inl ⟨j,b⟩) (embedR (S i) r) = 0 := by
  change A _ d (embedR (S i) r) (embedC (S j) (c j b)) = _
  by_contra h
  obtain ⟨p,he⟩ := supported h
  exact hne (congrArg Sigma.fst (loc_inj hs (a₁:=⟨i,r⟩) (a₂:=⟨j,p⟩) he.symm))

theorem extra (r : FreeRow d S) (i : I) (b : B i) :
    coords (combine S c) (.inl ⟨i,b⟩) r.val = 0 := by
  change A _ d r.val (embedC (S i) (c i b)) = _
  by_contra h
  obtain ⟨p,he⟩ := supported h
  exact r.property ⟨⟨i,p⟩,he⟩

theorem other (r : FreeRow d S) (i : I) (s : R (n i) d) :
    coords (combine S c) (.inr r) (embedR (S i) s) = 0 := by
  rw [coords,combine,root_column]
  exact ite_eq_right (fun he => r.property ⟨⟨i,s⟩,he⟩)

theorem extra_id (r s : FreeRow d S) :
    coords (combine S c) (.inr s) r.val = if r=s then 1 else 0 := by
  rw [coords,combine,root_column]
  by_cases h : r = s
  · subst s; rw [ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right (fun e => h (Subtype.ext e)),ite_eq_right h]

#print axioms loc_inj
end
end PowerPack
