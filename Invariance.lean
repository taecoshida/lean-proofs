module

public import Compare
public import Mathlib.SetTheory.Cardinal.SchroederBernstein

@[expose] public section

/-!
Transport on geometric realizations under actual continuous homotopies.
No finite generation or finiteness of the homology groups is needed.
-/
namespace VertexCounting
noncomputable section
open VChain VChain.Frame
open scoped unitInterval
variable {n : ℕ} {X Y : OnVertices n}

theorem map_eq_of_eq {A B : VChain.Frame} {K : Set A.I} {L : Set B.I}
    {u v : A.E →ₗ[ℤ] B.E} (hu : A.MapOn K B L u) (hv : A.MapOn K B L v)
    (he : u = v) (k : ℕ) (z : A.Hom K k) : hu.hom k z = hv.hom k z := by
  subst v
  rfl

theorem map_scale {A B : Type} [MetricSpace A] [MetricSpace B] [CompactSpace A]
    (f : C(A,B)) {r : ℝ} (hr : 0 < r) :
    ∃ s > 0, ∀ b ≤ s, SmallMap Set.univ b Set.univ r f := by
  obtain ⟨s,hs,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) r hr
  exact ⟨s,hs,fun _ hb => ⟨fun _ _ => trivial,fun _ _ _ _ e => h (e.trans_le hb)⟩⟩

/-- A homotopy left inverse on polyhedra yields an injection on the
homology of their original signed simplicial chain complexes. -/
theorem homology_embedding (hn : 0 < n) (f : C(points X,points Y))
    (g : C(points Y,points X)) (h : (g.comp f).Homotopic (ContinuousMap.id _)) (k : ℕ) :
    Nonempty (SH X k ↪ SH Y k) := by
  let _ := compact_points X
  let _ := compact_points Y
  obtain ⟨H⟩ := h
  obtain ⟨r,hr⟩ := good_scale X
  obtain ⟨t,ht⟩ := good_scale Y
  obtain ⟨d,hd,he⟩ := time_maps hr.1 H H.continuous
  obtain ⟨b,hb,hg⟩ := map_scale g hr.1
  let m := min b t
  have hm : GoodScale Y m := ht.smaller (lt_min hb ht.1) (min_le_right _ _)
  obtain ⟨c,hc,hf⟩ := map_scale f hm.1
  let a := min c (min d r)
  have ha : 0 < a := lt_min hc (lt_min hd hr.1)
  have ar : a ≤ r := (min_le_right c _).trans (min_le_right _ _)
  obtain ⟨hH,eH⟩ := he a ha ((min_le_right c _).trans (min_le_left _ _))
  have F := (hf a (min_le_left _ _)).onChains
  have G := (hg m (min_le_left _ _)).onChains
  have left (z : VH X a k) : G.hom k (F.hom k z) = (change_scale X ar).hom k z := by
    rw [← comp_hom G F]
    refine (map_eq_of_eq (G.comp F) (hH 0).onChains ?_ k z).trans
      ((eH k z).trans (map_eq_of_eq (hH 1).onChains (change_scale X ar) ?_ k z))
    · rw [push_comp]
      exact congrArg push (funext fun x => (H.map_zero_left x).symm)
    · exact (congrArg push (show (fun x => H (1,x)) = id from
        funext fun x => H.map_one_left x)).trans (push_id _)
  have inj : Function.Injective (F.hom k) := by
    intro x y hxy
    apply finer_injective (has_empty hn X) hr ha ar k
    rw [← left x,← left y,hxy]
  obtain ⟨ex⟩ := vietoris_comparison (has_empty hn X) (hr.smaller ha ar) k
  obtain ⟨ey⟩ := vietoris_comparison (has_empty hn Y) hm k
  exact ⟨⟨fun z => ey.symm (F.hom k (ex z)),ey.symm.injective.comp (inj.comp ex.injective)⟩⟩

theorem homology_card (hn : 0 < n)
    (e : ContinuousMap.HomotopyEquiv (points X) (points Y)) (k : ℕ) :
    Nat.card (HomotopyTypes.Homology X.val k) = Nat.card (HomotopyTypes.Homology Y.val k) := by
  obtain ⟨f⟩ := homology_embedding hn e.toFun e.invFun e.left_inv k
  obtain ⟨g⟩ := homology_embedding hn e.invFun e.toFun e.right_inv k
  obtain ⟨eq⟩ := Function.Embedding.antisymm f g
  rw [← simplex_hom,← simplex_hom]
  exact Nat.card_congr eq

end
end VertexCounting
#print axioms VertexCounting.homology_embedding
#print axioms VertexCounting.homology_card
