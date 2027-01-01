module
public import Polyhedron
@[expose] public section


/-!
Unconditional integral simplicial–singular comparison and a second proof
of Theorem 1.1 using precisely the original Comparison statement.
-/
namespace VertexCounting
open VChain VChain.Frame VChain.Sing Finset
open Filter Topology Asymptotics
noncomputable section
variable {n : ℕ} {X : OnVertices n}

theorem small_comparison [Nonempty (Fin n)] (he : ∅ ∈ X.val) (k : ℕ) :
    Nonempty (SH X k ≃ₗ[ℤ] (sing (points X)).Hom (tiny X) k) := by
  obtain ⟨f,hf,cf⟩ := (to_small X).lift
  obtain ⟨g,hg,cg⟩ := (cells_carrier he).lift
  have left (z : SH X k) : hg.hom k (hf.hom k z) = z := by
    rw [← comp_hom hg hf]
    refine ((principal_carrier X).equal (hg.comp hf) (identity _ _) ?_ ?_ z).trans (id_hom z)
    · intro F hF
      apply cg.send (cf F hF) Set.inter_subset_right
      intro p hp
      rintro G (rfl|⟨x,hx,e⟩)
      · exact empty_subset _
      · exact e.trans (hp.1 hx)
    · exact fun _ _ => gen (Finset.Subset.refl _) rfl
  have right (z : (sing (points X)).Hom (tiny X) k) :
      hf.hom k (hg.hom k z) = z := by
    rw [← comp_hom hf hg]
    refine ((around_small he).equal (hf.comp hg) (identity _ _) ?_ ?_ z).trans (id_hom z)
    · intro p hp
      apply cf.send (cg p hp) (cells_le he p)
      intro F hF
      exact localized_mono (fun _ h => cells_down p hF h)
    · intro p hp
      exact gen ⟨fun x hx => .inr ⟨x,hx,Finset.Subset.refl _⟩,hp⟩ rfl
  exact ⟨LinearEquiv.ofLinearMap (hf.hom k) (hg.hom k)
    (LinearMap.ext right) (LinearMap.ext left)⟩

/-- In every positive degree, the original presentation gives an integer
linear equivalence with the singular homology of the actual point space. -/
theorem integral_comparison (hn : 0 < n) (X : OnVertices n) (j : ℕ) (hj : 0 < j) :
    Nonempty (SimplicialRealization.ReducedHomology X.val (j+1) ≃ₗ[ℤ]
      ((integralHomology j).obj (TopCat.of (points X)))) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨e⟩ := small_comparison (has_empty hn X) (k+2)
  obtain ⟨f⟩ := small_iso (U := stars X) ⟨star_open X,stars_cover X⟩ (k+2)
  have h : Nonempty (SH X (k+2) ≃ₗ[ℤ]
      ((integralHomology (k+1)).obj (TopCat.of (points X)))) :=
    ⟨(e.trans f).trans (integral_equiv (points X) k).symm⟩
  unfold SH VChain.Frame.Hom VChain.Frame.D VChain.Frame.Z at h
  rw [simplex_ch,simplex_ch] at h
  exact h

end
end VertexCounting
#print axioms VertexCounting.integral_comparison
