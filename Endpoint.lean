module
public import ReindexTree
@[expose] public section

/-! A product decomposition selects a pair of vertices in the cube.
The common direct factor stays in place. -/
open HomotopyTypes Finset
namespace Layers
noncomputable section
variable {I J : Type}
def offLeft : I ⊕ J → Bool := Sum.elim (fun _ => true) (fun _ => false)
def joinOrders (m : I → ℕ) (n : J → ℕ) := Sum.elim m n

theorem distance_left [Fintype I] [Fintype J] :
    (different (fun _ => false) (offLeft (I:=I) (J:=J))).card = Fintype.card I := by
  classical
  have h : different (fun _ => false) (offLeft (I:=I) (J:=J)) =
      univ.image Sum.inl := by
    ext s
    cases s <;> simp [different,offLeft]
  rw [h,card_image_of_injective _ Sum.inl_injective,card_univ]

def start_equiv (m : I → ℕ) (n : J → ℕ) :
    (∀ k, ZMod (joinOrders m n k)) ≃+ (∀ k, ZMod (m k)) × (∀ k, ZMod (n k)) :=
  { Equiv.sumPiEquivProdPi (fun k => ZMod (joinOrders m n k)) with
    map_add' := fun _ _ => rfl }

def finish_equiv (m : I → ℕ) (n : J → ℕ) :
    groupAt (joinOrders m n) offLeft ≃+ (∀ k, ZMod (n k)) := by
  let f : groupAt (joinOrders m n) offLeft →+ (∀ k, ZMod (n k)) :=
    { toFun := fun x j => x ⟨Sum.inr j,Bool.false_ne_true⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  apply AddEquiv.ofBijective f
  constructor
  · intro x y h
    funext k
    obtain ⟨i|j,hk⟩ := k
    · exact (hk rfl).elim
    · exact congrFun h j
  · intro x
    let y : (∀ k, ZMod (joinOrders m n k)) := (start_equiv m n).symm (0,x)
    exact ⟨fun k => y k.val,rfl⟩

theorem dist_summand (G H : Type) [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H] :
    dist (G × H) H = dist G (ZMod 1) := by
  have he (i : Index) :
      gap (atIndex (G × H) i) (atIndex H i) = gap (atIndex G i) (atIndex (ZMod 1) i) := by
    have : Fact i.1.val.Prime := ⟨i.1.property⟩
    change gap (width i.1.val (G × H) i.2) (width i.1.val H i.2) =
      gap (width i.1.val G i.2) (width i.1.val (ZMod 1) i.2)
    rw [width_prod,trivial_width i.1.val (ZMod 1)]
    simp [gap]
  unfold dist
  simp_rw [he]
end
end Layers
#print axioms Layers.distance_left
#print axioms Layers.dist_summand
