module
public import ThreadOrder
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint

variable {I : Type}
abbrev D (k : I → ℕ) := Σ i, Fin (k i + 1)
abbrev Br (k : I → ℕ) := Σ i, Fin (k i)
abbrev Slots (k : I → ℕ) (h : ℕ) := D k ⊕ I ⊕ Fin h
abbrev P (k : I → ℕ) (h : ℕ) :=
  D k ⊕ D k ⊕ D k ⊕ D k ⊕ (D k × Bool) ⊕ (I × Bool) ⊕ Slots k h
abbrev Public (k : I → ℕ) (h : ℕ) := Option (I ⊕ I ⊕ P k h)
abbrev V (k : I → ℕ) (h : ℕ) := Switch.Site (Public k h) (D k)

abbrev X (k : I → ℕ) := D k × I × Bool
abbrev E (k : I → ℕ) (h : ℕ) :=
  (D k × Fin 10) ⊕ (Br k × Fin 4) ⊕ (X k × Fin 4) ⊕ (I × I) ⊕ (I × I) ⊕ (I × P k h)
abbrev Route (k : I → ℕ) (h : ℕ) := (D k × Fin 7) ⊕ (I × Fin 3) ⊕ Fin h
abbrev F (k : I → ℕ) (h : ℕ) :=
  (D k × Fin 9) ⊕ (Br k × Fin 5) ⊕ (X k × Fin 4) ⊕ (I × I) ⊕ (I × I) ⊕ (I × Route k h) ⊕ I

variable {k : I → ℕ} {h : ℕ}
abbrev lo (u : Br k) : D k := ⟨u.1,u.2.castSucc⟩
abbrev hi (u : Br k) : D k := ⟨u.1,u.2.succ⟩
abbrev init (k : I → ℕ) (i : I) : D k := ⟨i,0⟩
abbrev O : V k h := .inl none
abbrev Q (j : I) : V k h := .inl (some (.inl j))
abbrev Hub (j : I) : V k h := .inl (some (.inr (.inl j)))
abbrev pub (p : P k h) : V k h := .inl (some (.inr (.inr p)))
abbrev A (i : D k) : V k h := .inr (i,false)
abbrev B (i : D k) : V k h := .inr (i,true)
abbrev C (i : D k) : V k h := pub (.inl i)
abbrev Dt (i : D k) : V k h := pub (.inr (.inl i))
abbrev Zt (i : D k) : V k h := pub (.inr (.inr (.inl i)))
abbrev W (i : D k) : V k h := pub (.inr (.inr (.inr (.inl i))))
abbrev aux (i : D k) (b : Bool) : V k h := pub (.inr (.inr (.inr (.inr (.inl (i,b))))))
abbrev tip (j : I) (b : Bool) : V k h := pub (.inr (.inr (.inr (.inr (.inr (.inl (j,b)))))))
abbrev sep (p : Slots k h) : V k h := pub (.inr (.inr (.inr (.inr (.inr (.inr p))))))

variable [Fintype I] [DecidableEq I]
scoped instance vOrder : LinearOrder (V k h) :=
  let r := LinearOrder.lift' (Fintype.equivFin (V k h)) (Fintype.equivFin _).injective
  { r with
    toDecidableEq := inferInstanceAs (DecidableEq (V k h))
    compare := fun a b => @compareOfLessAndEq _ a b r.toLT (r.toDecidableLT a b) (inferInstanceAs (DecidableEq (V k h)))
    compare_eq_compareOfLessAndEq := fun _ _ => rfl }

omit [DecidableEq I] in
theorem digits : Fintype.card (D k) = Fintype.card (Br k) + Fintype.card I := by
  simp [D,Br,Fintype.card_sigma,sum_add_distrib]

omit [DecidableEq I] in
theorem size : Fintype.card (F k h) = Fintype.card (E k h) := by
  simp only [F,E,X,Route,P,Slots,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,digits]
  ring

omit [DecidableEq I] in
theorem vertices_count : Fintype.card (V k h) =
    1 + 5 * Fintype.card I + 9 * Fintype.card (D k) + h := by
  simp only [V,Switch.Site,Public,P,Slots,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_option,Fintype.card_fin]
  ring

def dx (k : I → ℕ) : Latin I (D k) := latin (by rw [digits]; omega)
def ix (I : Type) [Fintype I] : Latin I I := latin le_rfl
abbrev U (x : X k) : V k h := aux ((dx k).col x.2.1 x.1) x.2.2
abbrev L (i : D k) (j : I) : V k h := U (i,j,false)
abbrev R (i : D k) (j : I) : V k h := U (i,j,true)
abbrev left (i : I) : V k h := tip i false
abbrev right (i j : I) : V k h := tip ((ix I).col j i) true

def lock : I ↪ F k h := ⟨fun i => .inr (.inr (.inr (.inr (.inr (.inr i))))),
  by intro a b h; simpa using h⟩
abbrev digit (i : D k) (r : Fin 9) : F k h := .inl (i,r)
abbrev bridge (i : Br k) (r : Fin 5) : F k h := .inr (.inl (i,r))
abbrev extra (x : X k) (r : Fin 4) : F k h := .inr (.inr (.inl (x,r)))
abbrev ear (j i : I) : F k h := .inr (.inr (.inr (.inl (j,i))))
abbrev fan (j i : I) : F k h := .inr (.inr (.inr (.inr (.inl (j,i)))))
abbrev run (j : I) (t : Route k h) : F k h := .inr (.inr (.inr (.inr (.inr (.inl (j,t))))))
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.size
#print axioms OB.Rim.Joint.vertices_count
