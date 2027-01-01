module
public import Solution
@[expose] public section

/-! Forget the distinction between cycles before and after adding
top faces, and present the kernel by exactly the added columns. -/
open HomotopyTypes Finset
open scoped Classical
namespace Layers
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {X Y : Set (Finset V)} {d : ℕ}

def tops (d : ℕ) (X : Set (Finset V)) := univ.filter (fun F => F ∈ X ∧ F.card = d+1)
def extra (d : ℕ) (Y X : Set (Finset V)) := tops d X \ tops d Y

omit [LinearOrder V] in
@[simp] theorem mem_tops {F : Finset V} : F ∈ tops d X ↔ F ∈ X ∧ F.card = d+1 := by simp [tops]

theorem extra_spec (F : ↥(extra d Y X)) : F.val ∈ X ∧ F.val.card = d+1 :=
  mem_tops.mp (mem_sdiff.mp F.property).1

def added (d : ℕ) (Y X : Set (Finset V)) : (↥(extra d Y X) → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun w := ∑ F : ↥(extra d Y X), w F • cell F.val
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_smul' := by intros; simp [smul_sum,mul_smul]

theorem added_apply (w : ↥(extra d Y X) → ℤ) (F : ↥(extra d Y X)) :
    added d Y X w F.val = w F := by
  change (∑ i : ↥(extra d Y X), w i • cell i.val) F.val = _
  rw [Finset.sum_apply,sum_eq_single F]
  · simp [cell]
  · intro i _ hi
    have he : F.val ≠ i.val := fun e => hi (Subtype.ext e.symm)
    simp [cell,he]
  · simp

theorem added_chain (w : ↥(extra d Y X) → ℤ) :
    added d Y X w ∈ chains X (d+1) := by
  refine Submodule.sum_mem _ (fun F _ => Submodule.smul_mem _ _ ?_)
  intro G hg
  have he : G = F.val := by by_contra hn; exact hg (by simp [cell,hn])
  rw [he]
  exact extra_spec F

theorem remainder (Y : Set (Finset V)) (z : Finset V → ℤ) (hz : z ∈ chains X (d+1)) :
    z - added d Y X (fun i => z i.val) ∈ chains Y (d+1) := by
  let a := added d Y X (fun i => z i.val)
  have hs : z - a ∈ chains X (d+1) := Submodule.sub_mem _ hz (added_chain _)
  intro G hG
  obtain ⟨hx,hc⟩ := hs G hG
  refine ⟨?_,hc⟩
  by_contra hn
  have hm : G ∈ extra d Y X := mem_sdiff.mpr ⟨mem_tops.mpr ⟨hx,hc⟩,
    fun he => hn (mem_tops.mp he).1⟩
  apply hG
  rw [Pi.sub_apply,sub_eq_zero]
  exact (added_apply (fun i : ↥(extra d Y X) => z i.val) ⟨G,hm⟩).symm

theorem boundary_cycle (hy : ∀ F : Finset V, F.card = d → F ∈ Y)
    {u : Finset V → ℤ} (hu : u ∈ chains X (d+1)) : boundary u ∈ cycles Y d := by
  refine ⟨?_,boundary_boundary _⟩
  intro G hg
  rw [boundary_apply] at hg
  obtain ⟨v,hv,hv'⟩ := exists_ne_zero_of_sum_ne_zero hg
  have hc := (hu _ (right_ne_zero_of_mul hv')).2
  rw [card_insert_of_notMem (mem_compl.mp hv)] at hc
  exact ⟨hy G (Nat.succ.inj hc),Nat.succ.inj hc⟩

theorem incl (h : Y ⊆ X) (d : ℕ) : cycles Y d ≤ cycles X d := by
  intro z hz
  exact ⟨fun F hF => ⟨h (hz.1 F hF).1,(hz.1 F hF).2⟩,hz.2⟩

def push (h : Y ⊆ X) (d : ℕ) : Homology Y d →ₗ[ℤ] Homology X d :=
  Submodule.mapQ _ _ (Submodule.inclusion (incl h d)) (by
    intro z hz
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hz
    exact ⟨u,fun F hF => ⟨h (hu F hF).1,(hu F hF).2⟩,he⟩)

theorem push_surj (h : Y ⊆ X) (hy : ∀ F : Finset V, F.card = d → F ∈ Y) :
    Function.Surjective (push h d) := by
  intro x
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk (⟨z.val,fun F hh =>
    ⟨hy F (z.property.1 F hh).2,(z.property.1 F hh).2⟩,z.property.2⟩ : cycles Y d),rfl⟩

def rel (X : Set (Finset V)) (hy : ∀ F : Finset V, F.card = d → F ∈ Y) :
    (↥(extra d Y X) → ℤ) →ₗ[ℤ] Homology Y d :=
  Submodule.mkQ _ ∘ₗ ((boundary.comp (added d Y X)).codRestrict (cycles Y d)
    (fun w => boundary_cycle hy (added_chain w)))

theorem exact_faces (h : Y ⊆ X) (hy : ∀ F : Finset V, F.card = d → F ∈ Y) :
    (rel X hy).range = (push h d).ker := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    rw [LinearMap.mem_ker,rel,LinearMap.comp_apply,Submodule.mkQ_apply,push,
      Submodule.mapQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨_,added_chain w,rfl⟩
  · obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker,push,Submodule.mapQ_apply,Submodule.Quotient.mk_eq_zero]
    rintro ⟨u,hu,he⟩
    change boundary u = z.val at he
    refine ⟨fun i => u i.val,?_⟩
    rw [rel,LinearMap.comp_apply,Submodule.mkQ_apply,← sub_eq_zero,← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨_,Submodule.neg_mem _ (remainder Y u hu),?_⟩
    rw [map_neg,map_sub,he,neg_sub]
    rfl
end
end Layers
#print axioms Layers.push_surj
#print axioms Layers.exact_faces
