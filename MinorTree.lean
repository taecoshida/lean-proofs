module
public import MaximalMinor
public import Minima
@[expose] public section


/-! The complex selected by a nonzero minor has zero top cycles
and is rationally acyclic. -/
open Finset Matrix HomotopyTypes VertexCost
namespace Kalai
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {d : ℕ}
variable (c : Row V d → Col V d)

theorem top_zero (h : (minor c).det ≠ 0) (z : Finset V → ℤ)
    (hz : z ∈ chains (faces c) (d+1)) (hb : boundary z = 0) : z = 0 := by
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero h
  have hinj : Function.Injective (simplex c) := by
    intro i j he
    apply hi.injective
    funext G
    change boundary (cell (simplex c i)) G.val = boundary (cell (simplex c j)) G.val
    rw [he]
  have he : (∑ i, z (simplex c i) • cell (simplex c i)) = z := by
    rw [← sum_image (f:=fun F => z F • cell F) hinj.injOn]
    conv_rhs => rw [eq_sum_cell z]
    refine sum_subset (subset_univ _) (fun F _ hn => ?_)
    have h0 : z F = 0 := by
      by_contra hne
      obtain ⟨hh,hc⟩ := hz F hne
      rcases hh with hh|⟨i,rfl⟩
      · omega
      exact hn (mem_image_of_mem _ (mem_univ i))
    rw [h0,zero_smul]
  have hf := congrArg (proj d ∘ boundary) he
  simp only [Function.comp_apply,map_sum,map_smul,hb,map_zero] at hf
  have h0 := Fintype.linearIndependent_iff.mp hi (fun i => z (simplex c i)) hf
  conv_lhs => rw [← he]
  exact sum_eq_zero (fun i _ => by rw [h0,zero_smul])

theorem away (h : (minor c).det ≠ 0) {k : ℕ} (hk : k ≠ d) :
    Subsingleton (Homology (faces c) k) := by
  have key : ∀ x : Homology (faces c) k, x = 0 := by
    intro x
    obtain ⟨⟨z,hz,hb⟩,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rcases lt_or_gt_of_ne hk with hl|hr
    · rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_comap]
      change z ∈ _
      rw [cycle_eq hb]
      refine Submodule.sum_mem _ (fun q hq => ?_)
      by_cases h0 : z q = 0
      · rw [h0,zero_smul]; exact Submodule.zero_mem _
      refine Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ?_)
      intro F hF
      have he : F = insert ⊥ q := by by_contra hn; exact hF (by simp [cell,hn])
      have hc : F.card = k+1 := by
        rw [he,card_insert_of_notMem (mem_filter.mp hq).2,(hz q h0).2]
      exact ⟨Or.inl (by omega),hc⟩
    · have he : z = 0 := by
        by_cases e : k = d+1
        · subst k; exact top_zero c h z hz hb
        funext G
        by_contra hn
        obtain ⟨hh,hc⟩ := hz G hn
        have := size_bound c hh
        omega
      rw [show (⟨z,hz,hb⟩ : cycles (faces c) k) = 0 from Subtype.ext he,
        Submodule.Quotient.mk_zero]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

theorem tree_acyclic (h : (minor c).det ≠ 0) : RationalAcyclic (faces c) := by
  apply rational_acyclic
  intro k
  by_cases e : k = d
  · subst k
    exact (Nat.card_pos_iff.mp ((order c h).symm ▸ Int.natAbs_pos.mpr h)).2
  have := away c h e
  infer_instance

theorem minor_tree {n : ℕ} [NeZero n] (hd : 1 ≤ d) (hn : d+1 ≤ n)
    (u : Row (Fin n) d → Col (Fin n) d) (h : (minor u).det ≠ 0) :
    treeAt d (Homology (faces u) d) n := by
  have hp : 0 < Fintype.card (Row (Fin n) d) := by
    rw [row_count,Fintype.card_fin]; exact Nat.choose_pos (by omega)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hp
  exact ⟨faces u,⟨complex u,fun v => Or.inl (by simpa using hd),fun _ hg => size_bound u hg,
    simplex u i, Or.inr ⟨i,rfl⟩, top_size u i⟩,
    fun _ hh => Or.inl hh,tree_acyclic u h,⟨AddEquiv.refl _⟩⟩
end
end Kalai
#print axioms Kalai.tree_acyclic
#print axioms Kalai.minor_tree
