import Frames
import Neighbors
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


abbrev Vec := Fin 2 → R
def lattice (A : Mat) : Set Vec := Set.range (A.mulVec)
variable {A B C : Mat}

theorem contains_iff : lattice A ⊆ lattice B ↔ ∃ C : Mat, A = B*C := by
  constructor
  · intro h
    have hv (j : Fin 2) : ∃ v, B *ᵥ v = A.col j :=
      h ⟨Pi.single j 1,A.mulVec_single_one j⟩
    choose f hf using hv
    refine ⟨Matrix.of (fun i j => f j i),Matrix.ext fun i j => ?_⟩
    exact (congrFun (hf j) i).symm
  rintro ⟨C,rfl⟩ _ ⟨v,rfl⟩
  exact ⟨C *ᵥ v,mulVec_mulVec _ _ _⟩

theorem equal_lattice (hb : B.det ≠ 0) :
    lattice A = lattice B ↔ ∃ U : Mat, IsUnit U.det ∧ A = B * U := by
  constructor
  · intro h
    obtain ⟨U,hu⟩ := contains_iff.mp h.subset
    obtain ⟨V,hv⟩ := contains_iff.mp h.symm.subset
    have eq : U*V = 1 := cancel hb (by rw [← mul_assoc,← hu,← hv,mul_one])
    have hv' := congrArg Matrix.det eq
    rw [det_mul,det_one] at hv'
    exact ⟨U,⟨⟨U.det,V.det,hv',by rw [mul_comm,hv']⟩,rfl⟩,hu⟩
  rintro ⟨U,hu,rfl⟩
  exact Set.Subset.antisymm (contains_iff.mpr ⟨U,rfl⟩)
    (contains_iff.mpr ⟨U⁻¹,by rw [mul_assoc,mul_nonsing_inv _ hu,mul_one]⟩)

theorem homothety (hb : B.det ≠ 0) :
    Same A B ↔ ∃ s t : R, s ≠ 0 ∧ t ≠ 0 ∧ lattice (s • A) = lattice (t • B) := by
  constructor
  · rintro ⟨s,t,U,hs,ht,hu,he⟩
    exact ⟨s,t,hs,ht,(equal_lattice (by rw [det_smul];exact mul_ne_zero (pow_ne_zero _ ht) hb)).mpr
      ⟨U,hu,by rw [smul_mul_assoc];exact he⟩⟩
  rintro ⟨s,t,hs,ht,he⟩
  obtain ⟨U,hu,he'⟩ := (equal_lattice (B:=t • B)
    (by rw [det_smul];exact mul_ne_zero (pow_ne_zero _ ht) hb)).mp he
  exact ⟨s,t,U,hs,ht,hu,by rw [← smul_mul_assoc];exact he'⟩

def cls (A : Mat) : Set Mat := {B | Same B A}
abbrev Vertex := {S : Set Mat // ∃ A : Mat, A.det ≠ 0 ∧ S = cls A}
def vertex (A : Mat) (ha : A.det ≠ 0) : Vertex := ⟨cls A,A,ha,rfl⟩

theorem vertex_eq {ha : A.det ≠ 0} {hb : B.det ≠ 0} :
    vertex A ha = vertex B hb ↔ Same A B := by
  constructor
  · intro h
    have hh : cls A = cls B := congrArg Subtype.val h
    have hm : A ∈ cls A := Same.rfl A
    rwa [hh] at hm
  intro h
  exact Subtype.ext (Set.ext fun _ => ⟨fun he => Same.trans he h,fun he => Same.trans he h.symm⟩)

theorem rep (X : Vertex) : ∃ (A : Mat) (ha : A.det ≠ 0), X = vertex A ha := by
  obtain ⟨A,ha,he⟩ := X.property
  exact ⟨A,ha,Subtype.ext he⟩

#print axioms homothety
#print axioms vertex_eq
end
end KSProbe.BT
