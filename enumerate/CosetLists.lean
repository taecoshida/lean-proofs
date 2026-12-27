import GlueRules
import PHYSICS_NOGO_C01_LEAN_R2_COSETTREE
/-! The nine and seven involutions at the two base vertices give all tables. -/
namespace KSProbe.Search
open Finset
noncomputable section

def atBase {I : Type} [Fintype I] {H : Subgroup SO3} {m : I → SO3} {k : I → I → Option I}
    (t : InvolTable H m k) (le : H ≤ Gam) {v : CV}
    (hv : MulAction.stabilizer Gam v = H.subgroupOf Gam) : Table Gam v where
  keys := univ.toList.map (fun i => (⟨m i,le (t.mem i).1⟩ : Gam))
  spec r := by
    rw [List.mem_map,St,hv,Subgroup.mem_subgroupOf,← isInvol_coe]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact t.mem i
    · rintro ⟨a,b⟩
      obtain ⟨i,hi⟩ := t.surj r a b
      exact ⟨i,mem_toList.mpr (mem_univ _),Subtype.ext hi⟩

def bases : Bool → CV
  | false => rootV
  | true => midV

def localLists : ∀ b, Table Gam (bases b)
  | false => atBase tableO Octa_le_Gam arithmeticTree_coset.stab_root
  | true => atBase tableD Dih_le_Gam arithmeticTree_coset.stab_mid

theorem lengths : (localLists false).keys.length = 9 ∧ (localLists true).keys.length = 7 := by
  simp [localLists,atBase]

theorem countable : Countable Gam :=
  Function.Injective.countable (f := fun g : Gam => fun i j : Fin 3 => (g : SO3).val i j)
    (fun _ _ h => Subtype.ext (Subtype.ext h))

theorem listing_exists : ∃ e : ℕ → Gam × Bool, Function.Surjective e := by
  let : Countable Gam := countable
  exact exists_surjective_nat _

def orbits (e : ℕ → Gam × Bool) (he : Function.Surjective e) : Orbits Gam CV where
  base := bases
  table := localLists
  listing := e
  onto := by
    rintro (x|x)
    · obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨i,h⟩ := he (g,false)
      refine ⟨i,?_⟩
      rw [h]
      change g • rootV = _
      rw [rootV,smul_mkO,mul_one]
    · obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨i,h⟩ := he (g,true)
      refine ⟨i,?_⟩
      rw [h]
      change g • midV = _
      rw [midV,smul_mkD,mul_one]
end
end KSProbe.Search
#print axioms KSProbe.Search.lengths
#print axioms KSProbe.Search.listing_exists
#print axioms KSProbe.Search.orbits
