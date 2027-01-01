module

public import Subdivision

@[expose] public section

/-! The inclusion of the small singular chains induces an isomorphism.
This is proved directly on representatives, including the relative support
control needed for the closed faces of the polyhedron. -/
namespace VChain.Sing
noncomputable section
open VChain.Frame
variable {X A : Type} [TopologicalSpace X] [Nonempty A] {U : A → Set X} {k : ℕ}

def Cover (U : A → Set X) : Prop := (∀ i, IsOpen (U i)) ∧ ∀ x, ∃ i, x ∈ U i

theorem universal_down (X : Type) [TopologicalSpace X] : (sing X).Down Set.univ :=
  fun _ _ _ _ => Set.mem_univ _

theorem down_inter {K L : Set (Cell X)} (h : (sing X).Down K) (g : (sing X).Down L) :
    (sing X).Down (K ∩ L) := fun _ _ e a => ⟨h e.1 a,g e.2 a⟩

theorem inside_down (S : Set X) : (sing X).Down (inside S) :=
  fun _ _ h e => Set.Subset.trans e h

theorem small_boundary (hu : Cover U) {K : Set (Cell X)} (hk : (sing X).Down K)
    {z : Group X} (hz : z ∈ (sing X).ch (K ∩ under U) k) (hc : bd X z = 0)
    {w : Group X} (hw : w ∈ (sing X).ch K (k+1)) (he : bd X w = z) :
    ∃ t ∈ (sing X).ch (K ∩ under U) (k+1), bd X t = z := by
  obtain ⟨s,hs,hh⟩ := refine_chain hk U hu.1 hu.2 hw
  refine ⟨prism X hs z + subdiv X hs w,Submodule.add_mem _
    (prism_mem hs (down_inter hk (under_down _)) hz) (hh s hs le_rfl),?_⟩
  rw [map_add,sub_homotopy,sub_bd,hc,he,map_zero,sub_zero,sub_add_cancel]

theorem small_fills (hu : Cover U) (S : Set X) [ContractibleSpace S] :
    (sing X).Fills (inside S ∩ under U) := by
  intro k z hz hc
  obtain ⟨w,hw,he⟩ := inside_fills S (inc Set.inter_subset_left hz) hc
  exact small_boundary hu (inside_down S) hz hc hw he

omit [Nonempty A] in
theorem inclusion (U : A → Set X) :
    (sing X).MapOn (under U) (sing X) Set.univ LinearMap.id :=
  ⟨fun _ _ => gen (Set.mem_univ _) rfl,fun _ _ => rfl,rfl⟩

theorem small_iso (hu : Cover U) (k : ℕ) :
    Nonempty ((sing X).Hom (under U) k ≃ₗ[ℤ] SGroup X k) := by
  refine ⟨LinearEquiv.ofBijective ((inclusion U).hom k) ⟨?_,?_⟩⟩
  · intro x y
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      induction y using Submodule.Quotient.induction_on with
      | _ y =>
        change (Submodule.Quotient.mk ((inclusion U).cy k x) : SGroup X k) =
          Submodule.Quotient.mk ((inclusion U).cy k y) → _
        intro h
        apply (Submodule.Quotient.eq _).mpr
        have he := (Submodule.Quotient.eq _).mp h
        obtain ⟨w,hw,ew⟩ := (show ∃ w ∈ allCh X (k+1), bd X w = x.val - y.val from he)
        have hz : x.val - y.val ∈ (sing X).ch (Set.univ ∩ under U) k := by
          rw [Set.univ_inter]
          exact Submodule.sub_mem _ x.property.1 y.property.1
        have hc : bd X (x.val - y.val) = 0 := by
          rw [← ew,bb]
        have ht := small_boundary hu (universal_down X) hz hc hw ew
        rw [Set.univ_inter] at ht
        exact ht
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨s,hs,hh⟩ := refine_chain (universal_down X) U hu.1 hu.2
        (show x.val ∈ allCh X k from x.property.1)
      have hm := hh s hs le_rfl
      rw [Set.univ_inter] at hm
      have hx : bd X x.val = 0 := LinearMap.mem_ker.mp x.property.2
      have hcy : bd X (subdiv X hs x.val) = 0 := by rw [sub_bd,hx,map_zero]
      let y : (sing X).Z (under U) k :=
        ⟨subdiv X hs x.val,hm,LinearMap.mem_ker.mpr hcy⟩
      refine ⟨Submodule.Quotient.mk y,?_⟩
      symm
      change (Submodule.Quotient.mk x : SGroup X k) =
        Submodule.Quotient.mk ((inclusion U).cy k y)
      apply (Submodule.Quotient.eq _).mpr
      have hp := prism_mem hs (universal_down X) (show x.val ∈ allCh X k from x.property.1)
      have he := sub_homotopy hs x.val
      rw [hx,map_zero,sub_zero] at he
      exact ⟨_,hp,he⟩

end
end VChain.Sing
#print axioms VChain.Sing.small_fills
#print axioms VChain.Sing.small_iso
