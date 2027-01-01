module
public import JointProbe
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ} {h : ℕ}

theorem cover (x : D k → Bool) (v : V k h) (i : I) :
    ∃ t : F k h, v ∈ vertices (form x false t) ∧
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ sees i t s := by
  rcases v with (_|r|r|p)|⟨u,b⟩
  · exact ⟨digit (init k i) 8,mem_insert_self _ _,1,Or.inl rfl,root _⟩
  · refine ⟨fan i r,?_, -1,Or.inr rfl,center i r⟩
    simp only [form,fanFace]
    cases (path i).next r <;> simp [vertices]
  · exact ⟨ear i r,mem_insert_of_mem (mem_insert_self _ _),-1,Or.inr rfl,hub i r⟩
  · obtain ⟨t,e⟩ := visited i p
    refine ⟨run i t,?_, -1,Or.inr rfl,ordinary i t⟩
    change pub p ∈ vertices (Q i,walk i t)
    exact mem_insert_of_mem (e ▸ mem_insert_self _ _)
  by_cases e : u.1 = i
  · subst i
    refine ⟨digit u 5,?_, -1,Or.inr rfl,private_ab u⟩
    cases b <;> simp [vertices,form,cell,A,B]
  refine ⟨extra (u,i,false) 2,?_,1,Or.inl rfl,foreign_ab u i e⟩
  cases b <;> simp [vertices,form,outlet,A,B]

variable {d : I → ℕ}
theorem checked (lim : ∀ i, d i < 2^(k i + 1)) :
    (board k h).Sufficient (form (bits d) false) (form (bits d) true) lock d where
  same := same _
  vanish _ _ g hs he := forced g hs _ he
  amount i g hs he j := by
    rw [compute g hs _ (main_row i).1 he lim j,(main_row i).2]
    by_cases e : i = j <;> simp [unit,e]
  cover v i := by
    obtain ⟨t,ht,s,hsgn,hn,hp,he⟩ := cover (bits d) v i
    refine ⟨t,ht,hn,s,hsgn,fun g hs hg j => ?_⟩
    rw [compute g hs _ hp hg lim j,he,show unit t (lock j) = 0 from ite_eq_right (Ne.symm (hn j)),
      mul_zero,zero_add]

open scoped OB.Rim.Short
abbrev Index (k : I → ℕ) (h : ℕ) := (board k h).Index (F k h)
def arrangement (d : I → ℕ) := (board k h).fill (form (bits d) false)
def system (h : ℕ) (lim : ∀ i, d i < 2^(k i + 1)) :
    MultiSeal (arrangement (k:=k) (h:=h) d) d :=
  Edges.certifyMany (board k h) _ _ _ _ (checked lim) (Fintype.equivOfCardEq size)
def tree (h : ℕ) (pos : ∀ i, 0 < d i) (lim : ∀ i, d i < 2^(k i + 1)) :
    Complex (V k h) (Index k h) :=
  realizeRaw _ ((system h lim).independent pos)
def cut (h : ℕ) (pos : ∀ i, 0 < d i) (lim : ∀ i, d i < 2^(k i + 1)) :
    Cut (tree h pos lim) d := (system h lim).close pos

theorem result (h : ℕ) (pos : ∀ i, 0 < d i) (lim : ∀ i, d i < 2^(k i + 1)) :
    (tree h pos lim).Tree ∧ Nonempty ((tree h pos lim).H univ ≃+ ProdC d) ∧
    ∀ S, S ≠ univ → Module.IsTorsionFree ℤ ((tree h pos lim).H S) :=
  ⟨(cut h pos lim).tree pos,⟨(cut h pos lim).homology⟩,
    fun _ e => Complex.free_card _ ((cut h pos lim).detect ((system h lim).readable pos)) e⟩
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.checked
#print axioms OB.Rim.Joint.result
