module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic

@[expose] public section

/-!
Free augmented complexes. Degree is the number of vertices, so the augmentation
generator has degree zero. The carrier construction is over the integers.
The source can have arbitrarily many cells, including in each degree.
-/
namespace VChain
noncomputable section

structure Frame where
  I : Type
  E : Type
  [group : AddCommGroup E]
  b : Module.Basis I ℤ E
  d : E →ₗ[ℤ] E
  r : I → ℕ
  sub : I → I → Prop
  base : I
  base0 : r base = 0
  uniq : ∀ i, r i = 0 → i = base
  dd : ∀ z, d (d z) = 0
  faces : ∀ i, d (b i) ∈ Submodule.span ℤ
    (b '' {j | sub j i ∧ r j + 1 = r i})

attribute [instance] Frame.group

namespace Frame
variable {A B C : Frame}

def sp (A : Frame) (S : Set A.I) := Submodule.span ℤ (A.b '' S)
def ch (A : Frame) (S : Set A.I) (k : ℕ) := A.sp {i | i ∈ S ∧ A.r i = k}
def Down (A : Frame) (S : Set A.I) : Prop := ∀ ⦃i j⦄, i ∈ S → A.sub j i → j ∈ S
def Fills (A : Frame) (S : Set A.I) : Prop :=
  ∀ ⦃k z⦄, z ∈ A.ch S k → A.d z = 0 → ∃ w ∈ A.ch S (k+1), A.d w = z

variable {K K' : Set A.I} {L : Set B.I} {M : Set C.I} {k : ℕ}

theorem gen {i : A.I} (hi : i ∈ K) (he : A.r i = k) : A.b i ∈ A.ch K k :=
  Submodule.subset_span ⟨i,⟨hi,he⟩,rfl⟩

theorem inc (h : K ⊆ K') : A.ch K k ≤ A.ch K' k :=
  Submodule.span_mono (Set.image_mono fun _ hi => ⟨h hi.1, hi.2⟩)

theorem onSp {D : Type} [AddCommGroup D] {u v : A.E →ₗ[ℤ] D}
    {z : A.E} (hz : z ∈ A.sp K) (h : ∀ i ∈ K, u (A.b i) = v (A.b i)) :
    u z = v z := by
  have he : A.sp K ≤ LinearMap.ker (u - v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h i hi))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (he hz))

theorem toSp {D : Type} [AddCommGroup D] (u : A.E →ₗ[ℤ] D) {T : Submodule ℤ D}
    {z : A.E} (hz : z ∈ A.sp K) (h : ∀ i ∈ K, u (A.b i) ∈ T) :
    u z ∈ T := by
  have ht : A.sp K ≤ T.comap u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  exact ht hz

theorem face (i : A.I) :
    A.d (A.b i) ∈ A.sp {j | A.sub j i ∧ A.r j + 1 = A.r i} := A.faces i

theorem dzero {i : A.I} (h : A.r i = 0) : A.d (A.b i) = 0 := by
  have m := A.faces i
  simpa [h] using m

theorem dbase (A : Frame) : A.d (A.b A.base) = 0 := dzero A.base0

/-- A triangular system is solved by degree iteration and diagonal extraction. -/
theorem recursion (A B : Frame) (step : A.I → B.E → B.E) :
    ∃ u : A.E →ₗ[ℤ] B.E, ∀ i, u (A.b i) = step i (u (A.d (A.b i))) := by
  let f : ℕ → A.E →ₗ[ℤ] B.E := Nat.rec 0 (fun _ u =>
    A.b.constr ℤ fun i => step i (u (A.d (A.b i))))
  have fs (k : ℕ) (i : A.I) :
      f (k+1) (A.b i) = step i (f k (A.d (A.b i))) :=
    A.b.constr_basis ℤ _ i
  have stable (k l : ℕ) (i : A.I) (hk : A.r i < k) (hl : A.r i < l) :
      f k (A.b i) = f l (A.b i) := by
    induction k generalizing l i with
    | zero => omega
    | succ k ih =>
      cases l with
      | zero => omega
      | succ l =>
        rw [fs, fs]
        apply congrArg (step i)
        apply onSp (face i)
        rintro j ⟨_,hj⟩
        exact ih l j (by omega) (by omega)
  let u := A.b.constr ℤ fun i => f (A.r i + 1) (A.b i)
  refine ⟨u, fun i => ?_⟩
  rw [show u (A.b i) = f (A.r i + 1) (A.b i) from A.b.constr_basis ℤ _ i, fs]
  apply congrArg (step i)
  apply onSp (face i)
  rintro j ⟨_,hj⟩
  rw [show u (A.b j) = f (A.r j + 1) (A.b j) from A.b.constr_basis ℤ _ j, hj]

structure MapOn (A : Frame) (K : Set A.I) (B : Frame) (L : Set B.I)
    (u : A.E →ₗ[ℤ] B.E) : Prop where
  mem : ∀ i ∈ K, u (A.b i) ∈ B.ch L (A.r i)
  comm : ∀ i ∈ K, B.d (u (A.b i)) = u (A.d (A.b i))
  aug : u (A.b A.base) = B.b B.base

def Carried (A : Frame) (K : Set A.I) (B : Frame) (P : A.I → Set B.I)
    (u : A.E →ₗ[ℤ] B.E) : Prop :=
  ∀ i ∈ K, u (A.b i) ∈ B.ch (P i) (A.r i)

structure Carrier (A : Frame) (K : Set A.I) (B : Frame) (L : Set B.I)
    (P : A.I → Set B.I) : Prop where
  down : A.Down K
  mono : ∀ ⦃i j⦄, i ∈ K → A.sub j i → P j ⊆ P i
  target : ∀ i ∈ K, P i ⊆ L
  aug : ∀ i ∈ K, B.base ∈ P i
  fill : ∀ i ∈ K, A.r i ≠ 0 → B.Fills (P i)

variable {u v : A.E →ₗ[ℤ] B.E} {w : B.E →ₗ[ℤ] C.E} {P : A.I → Set B.I}

theorem MapOn.maps (hu : A.MapOn K B L u) {z : A.E} (hz : z ∈ A.ch K k) :
    u z ∈ B.ch L k := by
  apply toSp u hz
  rintro i ⟨hi,rfl⟩
  exact hu.mem i hi

theorem MapOn.dmap (hu : A.MapOn K B L u) {z : A.E} (hz : z ∈ A.ch K k) :
    B.d (u z) = u (A.d z) :=
  onSp (u := B.d.comp u) (v := u.comp A.d) hz fun i hi => hu.comm i hi.1

theorem MapOn.comp (hw : B.MapOn L C M w) (hu : A.MapOn K B L u) :
    A.MapOn K C M (w.comp u) where
  mem i hi := hw.maps (hu.mem i hi)
  comm i hi := by simp only [LinearMap.comp_apply, hw.dmap (hu.mem i hi), hu.comm i hi]
  aug := by simp [hu.aug, hw.aug]

theorem identity (A : Frame) (K : Set A.I) : A.MapOn K A K LinearMap.id :=
  ⟨fun _ hi => gen hi rfl, fun _ _ => rfl, rfl⟩

theorem Carried.sub (hu : A.Carried K B P u) {Q : A.I → Set B.I}
    (hh : ∀ i ∈ K, P i ⊆ Q i) : A.Carried K B Q u :=
  fun i hi => inc (hh i hi) (hu i hi)

theorem Carried.send (hu : A.Carried K B P u) {z : A.E} (hz : z ∈ A.ch K' k)
    (hk : K' ⊆ K) (hl : ∀ i ∈ K', P i ⊆ L) : u z ∈ B.ch L k := by
  apply toSp u hz
  rintro i ⟨hi,rfl⟩
  exact inc (hl i hi) (hu i (hk hi))

theorem Carrier.lift (hp : A.Carrier K B L P) :
    ∃ u, A.MapOn K B L u ∧ A.Carried K B P u := by
  classical
  let step (i : A.I) (z : B.E) := if A.r i = 0 then B.b B.base else
    if h : ∃ w ∈ B.ch (P i) (A.r i), B.d w = z then h.choose else 0
  obtain ⟨u,hu⟩ := recursion A B step
  have good (i : A.I) (hi : i ∈ K) :
      u (A.b i) ∈ B.ch (P i) (A.r i) ∧ B.d (u (A.b i)) = u (A.d (A.b i)) := by
    induction i using (measure A.r).wf.induction with
    | h i ih =>
      by_cases hz : A.r i = 0
      · rw [hu, dzero hz, map_zero, show step i 0 = B.b B.base by simp [step,hz]]
        exact ⟨gen (hp.aug i hi) (B.base0.trans hz.symm), dbase B⟩
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
      have hm : u (A.d (A.b i)) ∈ B.ch (P i) k := by
        apply toSp u (face i)
        rintro j ⟨hj,e⟩
        rw [← show A.r j = k by omega]
        exact inc (hp.mono hi hj) (ih j (show A.r j < A.r i by omega) (hp.down hi hj)).1
      have hc : B.d (u (A.d (A.b i))) = 0 := by
        rw [← show u (A.d (A.d (A.b i))) = 0 by rw [A.dd, map_zero]]
        apply onSp (u := B.d.comp u) (v := u.comp A.d) (face i)
        rintro j ⟨hj,e⟩
        exact (ih j (show A.r j < A.r i by omega) (hp.down hi hj)).2
      have hw : ∃ w ∈ B.ch (P i) (A.r i), B.d w = u (A.d (A.b i)) := by
        rw [hk]
        exact hp.fill i hi hz hm hc
      rw [hu, show step i (u (A.d (A.b i))) = hw.choose by simp [step,hz,hw]]
      exact hw.choose_spec
  refine ⟨u, ⟨fun i hi => inc (hp.target i hi) (good i hi).1, fun i hi => (good i hi).2,
    ?_⟩,fun i hi => (good i hi).1⟩
  rw [hu]
  simp [step,A.base0]

end Frame
end
end VChain
#print axioms VChain.Frame.Carrier.lift
