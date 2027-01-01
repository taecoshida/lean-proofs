module

public import Transport
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

@[expose] public section

/-! Ordered tuples of points with repetitions, and alternating deletion.
Prepending one point gives an integral cone operator. -/
namespace VChain
open VChain.Frame
noncomputable section
variable {X Y : Type}

abbrev Words (X : Type) := List X →₀ ℤ

def letter (l : List X) : Words X := Finsupp.single l 1

def act {D : Type} [AddCommGroup D] (f : List X → D) : Words X →ₗ[ℤ] D :=
  Finsupp.basisSingleOne.constr ℤ f

@[simp] theorem act_letter {D : Type} [AddCommGroup D] (f : List X → D) (l : List X) :
    act f (letter l) = f l := by
  simpa only [Finsupp.coe_basisSingleOne,act,letter] using
    (Finsupp.basisSingleOne.constr_basis ℤ f l)

theorem words_ext {D : Type} [AddCommGroup D] {f g : Words X →ₗ[ℤ] D}
    (h : ∀ l, f (letter l) = g (letter l)) : f = g := by
  apply Finsupp.basisSingleOne.ext
  simpa only [Finsupp.coe_basisSingleOne,letter] using h

def cone (x : X) : Words X →ₗ[ℤ] Words X := act fun l => letter (x :: l)

@[simp] theorem cone_letter (x : X) (l : List X) : cone x (letter l) = letter (x :: l) :=
  act_letter _ _

def edges : List X → Words X
  | [] => 0
  | x :: l => letter l - cone x (edges l)

def del (X : Type) : Words X →ₗ[ℤ] Words X := act edges

@[simp] theorem del_nil : del X (letter []) = 0 := by simp [del,edges]
theorem del_cons (x : X) (l : List X) :
    del X (letter (x::l)) = letter l - cone x (del X (letter l)) := by simp [del,edges]

theorem del_cone (x : X) (z : Words X) : del X (cone x z) = z - cone x (del X z) := by
  have h : (del X).comp (cone x) = LinearMap.id - (cone x).comp (del X) := by
    apply words_ext
    intro l
    simp [del_cons]
  exact DFunLike.congr_fun h z

theorem del_del (z : Words X) : del X (del X z) = 0 := by
  have h : (del X).comp (del X) = 0 := by
    apply words_ext
    intro l
    change del X (del X (letter l)) = 0
    induction l with
    | nil => simp
    | cons x l ih => rw [del_cons,map_sub,del_cone,ih,map_zero,sub_zero,sub_self]
  exact DFunLike.congr_fun h z

def tupleSpan (l : List X) := Submodule.span ℤ
  (letter '' {m : List X | m ⊆ l ∧ m.length + 1 = l.length})

theorem del_span (l : List X) : del X (letter l) ∈ tupleSpan l := by
  induction l with
  | nil => rw [del_nil]; exact Submodule.zero_mem _
  | cons x l ih =>
    rw [del_cons]
    apply Submodule.sub_mem
    · exact Submodule.subset_span ⟨l,⟨List.subset_cons_of_subset x (by exact fun _ h => h),rfl⟩,rfl⟩
    · have h : tupleSpan l ≤ (tupleSpan (x::l)).comap (cone x) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨m,⟨h,e⟩,rfl⟩
        change cone x (letter m) ∈ tupleSpan (x::l)
        rw [cone_letter]
        refine Submodule.subset_span ⟨x::m,⟨?_,?_⟩,rfl⟩
        · intro y hy
          rcases List.mem_cons.mp hy with h'|h'
          · exact List.mem_cons.mpr (.inl h')
          · exact List.mem_cons.mpr (.inr (h h'))
        · simp only [List.length_cons,e]
      exact h ih

abbrev tuples (X : Type) : Frame where
  I := List X
  E := Words X
  b := Finsupp.basisSingleOne
  d := del X
  r := List.length
  sub := (· ⊆ ·)
  base := []
  base0 := rfl
  uniq _ := List.length_eq_zero_iff.mp
  dd := del_del
  faces l := by
    simp only [Finsupp.coe_basisSingleOne]
    exact del_span l

@[simp] theorem tuple_b (l : List X) : (tuples X).b l = letter l := by
  change (Finsupp.basisSingleOne : Module.Basis (List X) ℤ (Words X)) l = _
  simp [letter]

def push (f : X → Y) : Words X →ₗ[ℤ] Words Y := act fun l => letter (l.map f)

@[simp] theorem push_letter (f : X → Y) (l : List X) :
    push f (letter l) = letter (l.map f) := act_letter _ _

theorem push_cone (f : X → Y) (x : X) (z : Words X) :
    push f (cone x z) = cone (f x) (push f z) := by
  have h : (push f).comp (cone x) = (cone (f x)).comp (push f) := by
    apply words_ext
    intro l
    simp
  exact DFunLike.congr_fun h z

theorem push_del (f : X → Y) (l : List X) :
    del Y (push f (letter l)) = push f (del X (letter l)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [push_letter,List.map_cons,del_cons,del_cons,map_sub,push_cone,← ih,push_letter]

theorem push_map {K : Set (List X)} {L : Set (List Y)} (f : X → Y)
    (hf : ∀ l ∈ K, l.map f ∈ L) : (tuples X).MapOn K (tuples Y) L (push f) := by
  constructor
  · intro l hl
    rw [tuple_b,push_letter,← tuple_b]
    exact gen (hf l hl) (List.length_map f)
  · intro l _
    rw [tuple_b]
    exact push_del f l
  · rw [tuple_b,tuple_b]
    exact push_letter f []

theorem push_comp (f : X → Y) {Z : Type} (g : Y → Z) :
    (push g).comp (push f) = push (g ∘ f) := by
  apply words_ext
  intro l
  simp

theorem push_id (X : Type) : push (id : X → X) = LinearMap.id := by
  apply words_ext
  intro l
  simp

theorem cone_fills {K : Set (List X)} (x : X) (h : ∀ l ∈ K, x::l ∈ K) :
    (tuples X).Fills K := by
  intro k z hz hc
  refine ⟨cone x z,?_,?_⟩
  · apply toSp (cone x) hz
    rintro l ⟨hl,rfl⟩
    rw [tuple_b,cone_letter,← tuple_b]
    exact gen (h _ hl) rfl
  · change del X z = 0 at hc
    change del X (cone x z) = z
    rw [del_cone,hc,map_zero,sub_zero]

end
end VChain
#print axioms VChain.del_del
#print axioms VChain.push_map
#print axioms VChain.cone_fills
