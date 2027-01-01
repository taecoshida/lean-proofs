module
public import Reading
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
variable {P U W X H : Type} [Fintype P] [DecidableEq P] [Fintype U] [Fintype W]
  [AddCommGroup X] [AddCommGroup H] {d n : ℕ}

theorem span_all (M : Matrix P P ℤ)
    (h : ∀ (H : Type) [AddCommGroup H] (x : P → H), act M x = 0 → x = 0) :
    (Submodule.span ℤ (Set.range (fun i => M i))) = ⊤ := by
  let S := Submodule.span ℤ (Set.range (fun i => M i))
  let x := fun p => S.mkQ (Pi.single p (1:ℤ))
  have e : act M x = 0 := by
    funext i
    have he : ∑ p, (M i p) • (Pi.single p (1:ℤ) : P → ℤ) = (fun i => M i) i := by
      ext j
      simp [Pi.single_apply]
    rw [act]
    unfold x
    simp only [← map_smul,← map_sum,he]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨_,rfl⟩)
  have hh := h _ x e
  apply top_unique
  intro z _
  have he : ∑ p, z p • (Pi.single p (1:ℤ) : P → ℤ) = z := by
    ext j
    simp [Pi.single_apply]
  rw [← he]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem S _ ((Submodule.Quotient.mk_eq_zero S).mp (congrFun hh i))

theorem inverse (M : Matrix P P ℤ)
    (h : ∀ (H : Type) [AddCommGroup H] (x : P → H), act M x = 0 → x = 0) :
    ∃ B : Matrix P P ℤ, B * M = 1 := by
  have hs := span_all M h
  have H (i : P) : (Pi.single i (1:ℤ) : P → ℤ) ∈ Submodule.span ℤ (Set.range (fun i => M i)) :=
    hs.symm ▸ Submodule.mem_top
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (H i)
  refine ⟨.of a,?_⟩
  ext i j
  have hh := congrFun (ha i) j
  simp only [Pi.single_apply] at hh
  simpa [Matrix.mul_apply,Matrix.one_apply,eq_comm] using hh

def extend (r : P → Finset (Fin n)) (x : P → H) (q : Finset (Fin n)) :=
  if e : q ∈ Set.range r then x e.choose else 0

omit [DecidableEq P] in
theorem zero_ext (r : P → Finset (Fin n)) (x : P → H) (q) (h : q ∉ Set.range r) :
    extend r x q = 0 := dite_eq_right h

omit [DecidableEq P] in
theorem val_ext {r : P → Finset (Fin n)} (hr : Function.Injective r) (x : P → H) (p : P) :
    extend r x (r p) = x p := by
  have e : r p ∈ Set.range r := ⟨_,rfl⟩
  rw [extend,dite_eq_left e,hr e.choose_spec]

variable [NeZero n]
omit [DecidableEq P] in
theorem lifted {r c : P → Finset (Fin n)} (hr : Function.Injective r)
    (a : ∀ i, ⊥ ∉ r i) (b : ∀ i, ⊥ ∉ c i) (x : P → H) (p : P) :
    facetSum (extend r x) (c p) =
      act (.of fun i j => boundary (cell (c i)) (r j)) x p := by
  rw [← facetSum_eq _ (b p)]
  let f := fun q => boundary (cell (c p)) q • extend r x q
  have h : ∑ q ∈ univ.filter (fun q => ⊥ ∉ q), f q = ∑ i, f (r i) := by
    rw [← sum_image (f:=f) (g:=r) hr.injOn]
    symm
    apply sum_subset
    · intro q h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,a i⟩
    intro q _ h
    have he : q ∉ Set.range r := fun ⟨i,hi⟩ => h (mem_image.mpr ⟨i,mem_univ _,hi⟩)
    simp [f,zero_ext _ _ _ he]
  simp only [f,val_ext hr] at h
  exact h

theorem assemble {r c : P → Finset (Fin n)} (hr : Function.Injective r)
    (a : ∀ i, ⊥ ∉ r i ∧ (r i).card = d) (b : ∀ i, (c i).card = d+1 ∧ ⊥ ∉ c i)
    (h : ∀ (H : Type) [AddCommGroup H] (g : Finset (Fin n) → H),
      (∀ q, q ∉ Set.range r → g q = 0) → (∀ i, facetSum g (c i) = 0) → ∀ i, g (r i) = 0) :
    ∃ D : Board n d P, D.r = r ∧ D.c = c := by
  obtain ⟨B,hB⟩ := inverse (.of fun i j => boundary (cell (c i)) (r j)) (by
    intro H _ x hx
    have eq := h H (extend r x) (zero_ext _ _) (fun i =>
      (lifted hr (fun j => (a j).1) (fun j => (b j).2) x i).trans (congrFun hx i))
    exact funext fun i => (val_ext hr x i).symm.trans (eq i))
  exact ⟨⟨r,c,fun i => ⟨NeZero.pos _,(a i).2,fun _ ha e => (a i).1 ((Fin.ext e : _ = ⊥) ▸ ha)⟩,
    fun i => ⟨(b i).1,fun _ hb e => (b i).2 ((Fin.ext e : _ = ⊥) ▸ hb)⟩,B,hB⟩,rfl,rfl⟩
end Film
end
#print axioms Film.assemble
