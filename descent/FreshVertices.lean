import FreshCosets
import LatticeGraph

open Matrix
open scoped Classical
namespace KSProbe.BT.Independent
noncomputable section

variable {A B : Mat} {g h : Gam}

def matrixOf (g : Gam) := (lift_matrix g).choose
theorem matrix_ok (g : Gam) : Lift g (matrixOf g) := (lift_matrix g).choose_spec

def project (x : Old) : Vertex :=
  Quotient.liftOn' x (fun g => vertex (matrixOf g) (matrix_ok g).1) (by
    intro g h he
    exact vertex_eq.mpr ((coset (matrix_ok g) (matrix_ok h)).mpr (Quotient.sound' he)))

theorem project_mk (ha : Lift g A) : project (g:Old) = vertex A ha.1 :=
  (vertex_eq (ha:=(matrix_ok g).1)).mpr (proportional (matrix_ok g) ha)

theorem injective : Function.Injective project := by
  intro a b
  induction a using QuotientGroup.induction_on with
  | _ g =>
    induction b using QuotientGroup.induction_on with
    | _ h =>
      rw [project_mk (matrix_ok g),project_mk (matrix_ok h),vertex_eq,coset (matrix_ok g) (matrix_ok h)]
      exact id

theorem onto : Function.Surjective project := by
  intro X
  obtain ⟨A,ha,rfl⟩ := rep X
  obtain ⟨g,B,U,hb,hu,rfl⟩ := generate A ha
  exact ⟨(g:Old),(project_mk hb).trans (vertex_eq.mpr (Same.change B hu).symm)⟩

def phi : Old ≃ Vertex := Equiv.ofBijective project ⟨injective,onto⟩

theorem phi_mk (ha : Lift g A) : phi (g:Old) = vertex A ha.1 := project_mk ha

theorem step (g : Gam) (i : Fin 4) :
    nextTo (phi (g:Old)) (phi ((g * RdG i : Gam):Old)) := by
  have hn := ((joined_iff g _).mpr ⟨i,rfl⟩).1
  have ha := matrix_ok g
  have hb := times ha (D_lift i)
  refine ⟨fun h => hn (phi.injective h.symm),_,_,ha.1,hb.1,phi_mk ha,phi_mk hb,
    contains_iff.mpr ⟨-D i,?_⟩,contains_iff.mpr ⟨D i,rfl⟩⟩
  rw [mul_assoc,mul_neg,D_sq,neg_smul,neg_neg,mul_smul_comm,mul_one]

theorem neighbor_iff (a b : Old) : nextTo (phi a) (phi b) ↔ joined a b := by
  induction a using QuotientGroup.induction_on with
  | _ g =>
    rw [joined_iff]
    constructor
    · intro h
      obtain ⟨B,hb,he⟩ := rep (phi b)
      rw [phi_mk (matrix_ok g),he] at h
      obtain ⟨i,hi⟩ := adjacent_factor h
      refine ⟨i,phi.injective ?_⟩
      rw [he,phi_mk (times (matrix_ok g) (D_lift i)),vertex_eq]
      exact hi
    rintro ⟨i,rfl⟩
    exact step _ _

theorem symm_next : Std.Symm nextTo := by
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := phi.surjective x
  obtain ⟨b,rfl⟩ := phi.surjective y
  rw [neighbor_iff,neighbor_iff]
  rintro ⟨h,c,ha,hb⟩
  exact ⟨Ne.symm h,c,hb,ha⟩

def tree : SimpleGraph Vertex where
  Adj := nextTo
  symm := symm_next
  loopless := ⟨fun _ h => h.1 rfl⟩


theorem lattice_is_tree : tree.IsTree := by_lattices _ (fun _ _ => Iff.rfl)

theorem phi_origin : phi ((1:Gam):Old) = origin := phi_mk unit_lift
#print axioms phi
#print axioms neighbor_iff
#print axioms lattice_is_tree
end
end KSProbe.BT.Independent
