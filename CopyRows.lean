module
public import DensityLimit
public import Rodl
@[expose] public section

open Finset HomotopyTypes Kalai Nibble.Blocks
open scoped Classical
namespace Assembly
noncomputable section
variable {m d k : ℕ}


abbrev R (m d : ℕ) := Row (Fin (m+1)) d
abbrev C (m d : ℕ) := Col (Fin (m+1)) d

def emb (S : Level m k) : Fin (k+1) ↪o Fin (m+1) :=
  OrderEmbedding.ofStrictMono
    (Fin.cons (α:=fun _ => Fin (m+1)) 0 (fun i => (S.val.orderEmbOfFin S.property i).succ))
    (Fin.strictMono_cons.mpr ⟨fun _ => Fin.succ_pos _,
      (Fin.succOrderEmb m).strictMono.comp (S.val.orderEmbOfFin S.property).strictMono⟩)

@[simp] theorem emb_bot (S : Level m k) : emb S ⊥ = ⊥ := by
  change emb S 0 = 0
  simp [emb]

theorem emb_succ (S : Level m k) (i : Fin k) :
    emb S i.succ = (S.val.orderEmbOfFin S.property i).succ := by simp [emb]

def embedR (S : Level m k) (r : R k d) : R m d :=
  ⟨r.val.map (emb S).toEmbedding,row_iff.mpr ⟨by
    rw [← emb_bot S,mem_map]
    rintro ⟨i,hi,h⟩
    exact root_missing r ((emb S).injective h ▸ hi), by rw [card_map,row_size]⟩⟩

def embedC (S : Level m k) (c : C k d) : C m d :=
  ⟨c.val.map (emb S).toEmbedding,col_iff.mpr (by rw [card_map,col_iff.mp c.property])⟩

theorem inside (S : Level m k) (r : R k d) :
    (embedR S r).val ⊆ S.val.map (Fin.succEmb m) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
  refine Fin.cases ?_ ?_ i hi
  · exact fun hn => (root_missing r hn).elim
  intro j _
  exact mem_map.mpr ⟨_,orderEmbOfFin_mem S.val S.property j,(emb_succ S j).symm⟩

variable {P : Finset (Level m k)}
def place (x : R k d × ↥P) := embedR x.2.val x.1

theorem place_inj (hp : Separated d P) : Function.Injective (place (P:=P) (d:=d)) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ he
  change embedR i.val r = embedR j.val s at he
  have hij : i = j := by
    by_contra hn
    have hle := inside i.val r
    rw [he] at hle
    have hl := card_le_card (subset_inter hle (inside j.val s))
    rw [row_size,← map_inter,card_map] at hl
    exact (hp _ i.property _ j.property (fun h => hn (Subtype.ext h))).not_ge hl
  subst j
  exact Prod.ext (Subtype.ext (map_injective _ (congrArg Subtype.val he))) rfl

#print axioms place_inj
end
end Assembly
