import NineData
import Labels

/-! The shared 27 triangles and the two alternatives. -/
namespace NineDeck
open OB Finset
set_option maxHeartbeats 2000000

def triangles (X : Complex V T) := univ.image X.tri
def common := (univ.erase (6 : T)).image Case1.X.tri

theorem one_exchange :
    common.card = 27 ∧
    ({2,3,8} : Finset V) ∉ common ∧ ({1,3,8} : Finset V) ∉ common ∧
    triangles Case1.X = insert {2,3,8} common ∧
    triangles Case2.X = insert {1,3,8} common := by
  have h : ∀ i : T, i ≠ 6 → Case1.X.tri i = Case2.X.tri i := by decide +kernel
  have he : common = (univ.erase (6 : T)).image Case2.X.tri :=
    Finset.image_congr (fun i hi => h i (mem_erase.mp hi).1)
  have h1 : Case1.X.tri 6 = ({2,3,8} : Finset V) := by decide +kernel
  have h2 : Case2.X.tri 6 = ({1,3,8} : Finset V) := by decide +kernel
  have rep (X : Complex V T) : triangles X =
      insert (X.tri 6) ((univ.erase (6 : T)).image X.tri) := by
    rw [← image_insert,insert_erase (mem_univ _)]
    rfl
  have fresh (X : Complex V T) : X.tri 6 ∉ (univ.erase (6 : T)).image X.tri := by
    rw [image_erase (show Function.Injective X.tri from X.distinct)]
    exact notMem_erase _ _
  rw [← h1,← h2]
  refine ⟨?_,fresh Case1.X,by rw [he]; exact fresh Case2.X,rep _,by rw [he]; exact rep _⟩
  unfold common
  rw [card_image_of_injective _ (show Function.Injective Case1.X.tri from Case1.X.distinct),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem different : Set.range Case1.X.tri ≠ Set.range Case2.X.tri := by
  intro h
  have z : ({2,3,8} : Finset V) ∈ Set.range Case1.X.tri := ⟨6,by decide +kernel⟩
  rw [h] at z
  obtain ⟨t,ht⟩ := z
  exact (show ∀ i : T, Case2.X.tri i ≠ ({2,3,8} : Finset V) by decide +kernel) t ht

theorem labelled_difference (xt : Case1.X.Tree) (yt : Case2.X.Tree) :
    ∃ S : Cards V, S.val.card = 3 ∧ ¬Nonempty (Case1.X.H S.val ≃+ Case2.X.H S.val) := by
  by_contra! h
  apply different
  apply labelled (by decide) xt yt
  intro S hs
  exact h S hs

abbrev Klein := ZMod 2 × ZMod 2

def twoCopies : (Fin 2 → ZMod 2) ≃+ Klein where
  toFun x := (x 0,x 1)
  invFun y := ![y.1,y.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem distinct_types : ¬Nonempty (ZMod 4 ≃+ Klein) := by
  rintro ⟨e⟩
  have h : ∀ x : Klein, x + x = 0 := by decide +kernel
  have t := h (e 1)
  rw [← map_add,← map_zero e] at t
  exact (show (1 : ZMod 4) + 1 ≠ 0 by decide +kernel) (e.injective t)
end NineDeck
#print axioms NineDeck.one_exchange
#print axioms NineDeck.different
#print axioms NineDeck.labelled_difference
#print axioms NineDeck.distinct_types
