module
public import GramBound
@[expose] public section


/-! Complete a maximal independent set of columns by coordinate vectors.
In the resulting finite quotient, two torsion representatives can have
the same class only if their difference is already an integral relation. -/
open Finset Module
namespace TorsionBound
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem short_basis (S : Set (I → ℤ)) (K : ℝ) (hk : 1 ≤ K)
    (hs : ∀ v ∈ S, ∑ i, ((v i : ℝ)^2) ≤ K) :
    ∃ (b : Basis I ℝ (I → ℝ)) (v : I → I → ℤ),
      (∀ i, embedZ (v i) = b i) ∧ (∀ i, ∑ j, (b i j)^2 ≤ K) ∧
      ∀ x ∈ S, ∀ i, v i ∉ S → b.equivFun (embedZ x) i = 0 := by
  classical
  let U := embedZ '' S
  let e := Pi.basisFun ℝ I
  let T := U ∪ Set.range e
  have ht : Submodule.span ℝ T = ⊤ := by
    apply top_unique
    rw [← e.span_eq]
    exact Submodule.span_mono Set.subset_union_right
  obtain ⟨B,hb,hspan,hli⟩ := exists_linearIndependent ℝ U
  have li : LinearIndepOn ℝ id B := hli
  have hbt : B ⊆ T := hb.trans Set.subset_union_left
  let C := li.extend hbt
  have hc : Submodule.span ℝ C = ⊤ := (li.span_extend_eq_span hbt).trans ht
  have hsub : B ⊆ C := li.subset_extend hbt
  have hct : C ⊆ T := li.extend_subset hbt
  let base : Basis C ℝ (I → ℝ) := Basis.mk (v:=fun i : C => i.val)
    (li.linearIndepOn_extend hbt) (by simpa using hc.ge)
  let q := base.indexEquiv e
  let b := base.reindex q
  have he : ∀ i, b i = (q.symm i).val := by
    intro i
    rw [show b = base.reindex q from rfl,Basis.reindex_apply]
    exact Basis.mk_apply _ _ _
  have hmem : ∀ i, b i ∈ T := fun i => (he i).symm ▸ hct (q.symm i).property
  have hv : ∀ i, ∃ v : I → ℤ, embedZ v = b i ∧ (b i ∈ U → v ∈ S) ∧
      ∑ j, (b i j)^2 ≤ K := by
    intro i
    by_cases hi : b i ∈ U
    · obtain ⟨v, h, eq⟩ := hi
      refine ⟨v,eq,fun _ => h,?_⟩
      rw [← eq]; exact hs v h
    obtain ⟨j,hj⟩ := (hmem i).resolve_left hi
    refine ⟨Pi.single j 1,?_,fun h => (hi h).elim,?_⟩
    · rw [← hj]; funext u
      simp [embedZ,e,Pi.basisFun_apply,Pi.single_apply]
    · rw [← hj]
      simpa [e,Pi.basisFun_apply,Pi.single_apply] using hk
  choose v h1 h2 h3 using hv
  refine ⟨b,v,h1,h3,?_⟩
  intro x hx i hi
  have hm : embedZ x ∈ Submodule.span ℝ B := by
    rw [hspan]
    exact Submodule.subset_span ⟨x,hx,rfl⟩
  generalize embedZ x = w at hm ⊢
  induction hm using Submodule.span_induction with
  | mem y hy =>
    let j := q ⟨y,hsub hy⟩
    have ej : b j = y := (he j).trans (by simp [j])
    have hij : i ≠ j := by
      rintro rfl
      exact hi (h2 _ (ej.symm ▸ hb hy))
    rw [← ej, Basis.equivFun_self,ite_eq_right hij.symm]
  | zero => simp
  | add _ _ _ _ h g => simp only [map_add,Pi.add_apply,h,g,zero_add]
  | smul _ _ _ h => simp only [map_smul,Pi.smul_apply,h,smul_zero]

theorem detect (S : Set (I → ℤ)) (b : Basis I ℝ (I → ℝ)) (v : I → I → ℤ)
    (hv : ∀ i, embedZ (v i) = b i)
    (hs : ∀ x ∈ S, ∀ i, v i ∉ S → b.equivFun (embedZ x) i = 0)
    {x : I → ℤ} (hx : x ∈ Submodule.span ℤ (Set.range v))
    {a : ℤ} (ha : a ≠ 0) (ht : a • x ∈ Submodule.span ℤ S) :
    x ∈ Submodule.span ℤ S := by
  have empty_coord : ∀ i, v i ∉ S → b.equivFun (embedZ x) i = 0 := by
    intro i hi
    have aux : b.equivFun (embedZ (a • x)) i = 0 := by
      generalize a • x = w at ht ⊢
      induction ht using Submodule.span_induction with
      | mem y hy => exact hs y hy i hi
      | zero => simp
      | add _ _ _ _ h g => simp only [map_add,Pi.add_apply,h,g,zero_add]
      | smul a y _ h => rw [map_smul,map_zsmul,Pi.smul_apply,h,smul_zero]
    rw [map_smul,map_zsmul,Pi.smul_apply,zsmul_eq_mul] at aux
    exact (mul_eq_zero.mp aux).resolve_left (by exact_mod_cast ha)
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases hi : v i ∈ S
  · exact Submodule.smul_mem _ _ (Submodule.subset_span hi)
  have hz := empty_coord i hi
  simp only [map_sum,map_smul,map_zsmul,hv] at hz
  rw [Finset.sum_apply] at hz
  simp only [Pi.smul_apply,Basis.equivFun_self] at hz
  rw [sum_eq_single i] at hz
  · have h : c i = 0 := by simpa using hz
    rw [h,zero_smul]; exact Submodule.zero_mem _
  · intro j _ hji
    rw [ite_eq_right hji,smul_zero]
  · simp

theorem torsion_representatives (S : Set (I → ℤ)) (K : ℝ) (hk : 1 ≤ K)
    (hs : ∀ v ∈ S, ∑ i, ((v i : ℝ)^2) ≤ K)
    {H : Type} (f : H → I → ℤ)
    (ht : ∀ x y, ∃ a : ℤ, a ≠ 0 ∧ a • (f x - f y) ∈ Submodule.span ℤ S)
    (hsep : ∀ x y, f x - f y ∈ Submodule.span ℤ S → x = y) :
    Finite H ∧ (Nat.card H : ℝ)^2 ≤ K ^ Fintype.card I := by
  obtain ⟨b,v,hv,hw,hz⟩ := short_basis S K hk hs
  let L := Submodule.span ℤ (Set.range v)
  have inj : Function.Injective (fun x => L.mkQ (f x)) := by
    intro x y he
    obtain ⟨a,ha,h⟩ := ht x y
    apply hsep
    apply detect S b v hv hz _ ha h
    apply (Submodule.Quotient.mk_eq_zero L).mp
    exact (map_sub L.mkQ (f x) (f y)).trans (sub_eq_zero.mpr he)
  obtain ⟨hf,hb⟩ := index_bound b v hv K hw
  have hc : (Nat.card H : ℝ) ≤ Nat.card ((I → ℤ) ⧸ L) := by
    exact_mod_cast Nat.card_le_card_of_injective _ inj
  exact ⟨Finite.of_injective _ inj,(pow_le_pow_left₀ (by positivity) hc 2).trans hb⟩
end
end TorsionBound
#print axioms TorsionBound.torsion_representatives
