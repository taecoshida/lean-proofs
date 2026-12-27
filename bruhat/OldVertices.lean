import LatticeClass
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


abbrev Old := Gam ⧸ OG
abbrev Mid := Gam ⧸ DG
variable {g h : Gam} {A B : Mat}

def matrixOf (g : Gam) := (all_lift g).choose
theorem matrix_ok (g : Gam) : Lift g (matrixOf g) := (all_lift g).choose_spec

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

/-- The action on lattice classes is independent of which integral lift represents g. -/
def act (g : Gam) (X : Vertex) : Vertex := phi (g • (phi.symm X))

theorem act_mk (ha : Lift g A) (B : Mat) (hb : B.det ≠ 0) :
    act g (vertex B hb) =
    vertex (A*B) (by rw [det_mul];exact mul_ne_zero ha.1 hb) := by
  obtain ⟨h,C,U,hc,hu,rfl⟩ := generate B hb
  have he : vertex (C*U) hb = phi (h:Old) := by
    rw [phi_mk hc]
    exact vertex_eq.mpr (Same.change C hu)
  rw [he,act,Equiv.symm_apply_apply]
  change phi ((g*h : Gam):Old) = _
  rw [phi_mk (times ha hc),vertex_eq]
  rw [← mul_assoc]
  exact (Same.change _ hu).symm

#print axioms injective
#print axioms onto
#print axioms act_mk
end
end KSProbe.BT
