import ThreeCosets
import BruhatTree
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


/-- The index condition holds for suitable representatives of each
adjacent pair. All inclusions are inclusions of actual column lattices. -/
theorem index_formula (x y : Vertex) : tree.Adj x y ↔
    x ≠ y ∧ ∃ (A B : Mat) (ha : A.det ≠ 0) (hb : B.det ≠ 0),
      x = vertex A ha ∧ y = vertex B hb ∧ lattice ((3:R) • A) ⊆ lattice B ∧
      lattice B ⊆ lattice A ∧ indexThree A B := by
  constructor
  · intro h
    obtain ⟨g,rfl⟩ := source x
    obtain ⟨i,rfl⟩ := (adjacent _ _).mp h
    have ha := matrix_ok g
    have hb := times ha (D_lift i)
    refine ⟨h.ne,_,_,ha.1,hb.1,phi_mk ha,phi_mk hb,contains_iff.mpr ⟨-D i,?_⟩,
      contains_iff.mpr ⟨D i,rfl⟩,step_index _ ha.1 i⟩
    rw [mul_assoc,mul_neg,D_sq,neg_smul,neg_neg,mul_smul_comm,mul_one]
  rintro ⟨hn,A,B,ha,hb,hx,hy,hl,hr,_⟩
  exact ⟨hn,A,B,ha,hb,hx,hy,hl,hr⟩

#print axioms index_formula
end
end KSProbe.BT
