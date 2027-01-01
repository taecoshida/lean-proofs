module
public import MinorTree
@[expose] public section


/-! Extend an independent subsystem by columns of the full simplex.
The added columns need not belong to the original complex. -/
open Finset HomotopyTypes Matrix Module TorsionBound
namespace Kalai
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V]

theorem completion (T : Set (Finset V)) (d : ℕ) :
    ∃ (c : Row V d → Col V d) (b : Basis (Row V d) ℝ (Row V d → ℝ)),
      (minor c).det ≠ 0 ∧ (∀ i, embedZ ((minor c).col i) = b i) ∧
      ∀ x ∈ columns T d, ∀ i, (minor c).col i ∉ columns T d →
        b.equivFun (embedZ x) i = 0 := by
  classical
  let U := embedZ '' (columns T d)
  let e := Pi.basisFun ℝ (Row V d)
  let W := Set.range (fun j => embedZ ((A V d).col j))
  have ht : Submodule.span ℝ W = ⊤ := by
    apply top_unique
    rw [← e.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨rootCol i,?_⟩
    funext j
    simp [embedZ,Matrix.col,root_column,e,Pi.basisFun_apply,Pi.single_apply]
  obtain ⟨B,hb,hspan,hli⟩ := exists_linearIndependent ℝ U
  have li : LinearIndepOn ℝ id B := hli
  have hbt : B ⊆ W := by
    intro x h
    obtain ⟨_,⟨F,_,hc,rfl⟩,rfl⟩ := hb h
    exact ⟨⟨F,col_iff.mpr hc⟩,rfl⟩
  let C := li.extend hbt
  have hc : Submodule.span ℝ C = ⊤ := (li.span_extend_eq_span hbt).trans ht
  have hsub : B ⊆ C := li.subset_extend hbt
  have hct : C ⊆ W := li.extend_subset hbt
  let base : Basis C ℝ (Row V d → ℝ) := Basis.mk (v:=fun i : C => i.val)
    (li.linearIndepOn_extend hbt) (by simpa using hc.ge)
  let q := base.indexEquiv e
  let b := base.reindex q
  have he : ∀ i, b i = (q.symm i).val := by
    intro i
    rw [show b = base.reindex q from rfl,Basis.reindex_apply]
    exact Basis.mk_apply _ _ _
  have hmem : ∀ i, b i ∈ W := fun i => (he i).symm ▸ hct (q.symm i).property
  choose c hv using hmem
  have hv' : ∀ i, embedZ ((minor c).col i) = b i := hv
  refine ⟨c,b,?_,hv',?_⟩
  · have hm : (minor c).map (fun x => (x:ℝ)) = e.toMatrix b := by
      ext i j
      simp [Basis.toMatrix_apply,← hv',embedZ,e,Matrix.col]
    have hn := (e.isUnit_det b).ne_zero
    rw [Basis.det_apply,← hm,← Int.cast_det] at hn
    exact fun h => hn (by rw [h,Int.cast_zero])
  intro x hx i hi
  have hm : embedZ x ∈ Submodule.span ℝ B := by
    rw [hspan]; exact Submodule.subset_span ⟨x,hx,rfl⟩
  generalize embedZ x = w at hm ⊢
  induction hm using Submodule.span_induction with
  | mem y hy =>
    let j := q ⟨y,hsub hy⟩
    have ej : b j = y := (he j).trans (by simp [j])
    have hij : i ≠ j := by
      rintro rfl
      obtain ⟨u,hu,heq⟩ := hb hy
      have h : (minor c).col j = u := by
        funext a
        have he' := congrFun ((hv' j).trans (ej.trans heq.symm)) a
        simpa [embedZ] using he'
      exact hi (h.symm ▸ hu)
    rw [← ej, Basis.equivFun_self,ite_eq_right hij.symm]
  | zero => simp
  | add _ _ _ _ h g => simp only [map_add,Pi.add_apply,h,g,zero_add]
  | smul _ _ _ h => simp only [map_smul,Pi.smul_apply,h,smul_zero]
end
end Kalai
#print axioms Kalai.completion
