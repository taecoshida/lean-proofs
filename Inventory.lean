module
public import Switch
@[expose] public section

noncomputable section
namespace OB.Switch
open Finset
variable {P I T : Type} [DecidableEq P] [Fintype I] [DecidableEq I] [Fintype T]
inductive Block (P I : Type) where
  | fixed : P → P → P → Block P I
  | both : I → P → Block P I
  | pair : I → P → P → Block P I
  | four : I → I → P → Block P I
def pub (p : P) : Site P I := .inl p
def va (i : I) : Site P I := .inr (i,false)
def vb (i : I) : Site P I := .inr (i,true)

def weight (f : State P I → ℕ) : Block P I → ℕ
  | .fixed u v w => f {pub u,pub v,pub w}
  | .both i u => f {va i,vb i,pub u}
  | .pair i u v => f {va i,pub u,pub v} + f {vb i,pub u,pub v}
  | .four i j p => f {va i,va j,pub p} + f {va i,vb j,pub p} +
      f {vb i,va j,pub p} + f {vb i,vb j,pub p}

def fixedTerm (e : P → ℕ) (s d : I → ℕ) : Block P I → ℕ
  | .fixed u v w => e u * e v * e w
  | .both i u => d i * e u
  | .pair i u v => s i * e u * e v
  | .four i j p => s i * s j * e p

def special (g : Data P I) (x : I → Bool) (f : State P I → ℕ) (i : I) :=
  (if x i then f {pub g.o,va i,pub (g.c i)} + f {pub g.o,vb i,pub (g.d i)}
   else f {pub g.o,va i,pub (g.d i)} + f {pub g.o,vb i,pub (g.c i)}) +
  ∑ p ∈ g.reads i, (f {va i,pub (g.c i),pub p} +
    f {va i,pub (g.d i),pub p} + f {pub g.o,vb i,pub p})

def inside (S t : State P I) : ℕ := if t ⊆ S then 1 else 0
omit [Fintype I] in
theorem triple (S : State P I) (u v w : Site P I) :
    inside S {u,v,w} = bit S u * bit S v * bit S w := by
  have h : ({u,v,w} : State P I) ⊆ S ↔ u ∈ S ∧ v ∈ S ∧ w ∈ S := by
    constructor
    · exact fun e => ⟨e (by simp),e (by simp),e (by simp)⟩
    · rintro ⟨hu,hv,hw⟩
      exact insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw))
  simp only [inside,h,bit]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [hu,hv,hw]

omit [Fintype I] in
theorem fixed_eval (S : State P I) (b0 : Block P I) :
    weight (inside S) b0 = fixedTerm (ext S) (fun i => a S i + b S i)
      (fun i => a S i * b S i) b0 := by
  cases b0 <;> simp only [weight,fixedTerm,triple,ext,a,b,va,vb,pub] <;> ring

omit [Fintype I] in
theorem special_eval (S : State P I) (g : Data P I) (x : I → Bool) (i : I) :
    special g x (inside S) i = term (x i) (ext S g.o) (ext S (g.c i))
      (ext S (g.d i)) (a S i) (b S i) (∑ p ∈ g.reads i, ext S p) := by
  unfold special term
  rw [sum_mul]
  congr 1
  · cases hi : x i <;> simp only [Bool.false_eq_true,↓reduceIte,triple,ext,a,b,va,vb,pub] <;> ring
  · apply sum_congr rfl
    intro p _
    simp only [triple,ext,a,b,va,vb,pub]
    ring

/- Identity for arbitrary weights on *individual* triangles, equivalently
equality of triangle multisets. The same static blocks work for every word. -/
variable {B : Type} [Fintype B]
def Inventory (X : Complex (Site P I) T) (g : Data P I) (blocks : B → Block P I)
    (x : I → Bool) := ∀ f : State P I → ℕ, ∑ t, f (X.tri t) =
      (∑ j, weight f (blocks j)) + ∑ i, special g x f i

def staticPart (blocks : B → Block P I) : Static P I :=
  fun e s d => ∑ j, fixedTerm e s d (blocks j)

theorem histogram {X : Complex (Site P I) T} {g : Data P I} {blocks : B → Block P I}
    {x : I → Bool} (h : Inventory X g blocks x) :
    X.num = count g (staticPart blocks) x := by
  funext S
  have a : X.num S = ∑ t, inside S (X.tri t) := by
    change Fintype.card {t : T // X.tri t ⊆ S} = _
    rw [Fintype.card_subtype]
    simp only [inside,sum_boole,Nat.cast_id]
  rw [a,h]
  simp only [fixed_eval,special_eval,count,staticPart]
end OB.Switch
