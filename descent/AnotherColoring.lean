import CosetDescent
/-! Adapted from PHYSICS_NOGO_C01_LEAN_R2_COSETTREE by Tae Coshida.
The non-tree fields are the original coset action checks. -/
open Matrix SimpleGraph
namespace KSProbe.BT.Independent

theorem via_lattices : ArithmeticTree cosetGraph oldV rootV midV where
  tree := coset_is_tree
  acts := by
    rintro g (a | a) (b | b) h
    · exact absurd h not_adj_inl
    · obtain ⟨t, rfl, rfl⟩ := h
      exact ⟨g * t, rfl, rfl⟩
    · obtain ⟨t, rfl, rfl⟩ := h
      exact ⟨g * t, rfl, rfl⟩
    · exact absurd h not_adj_inr
  pres := by rintro g (a | a) <;> exact Iff.rfl
  root_old := trivial
  kinds := by
    rintro (a | a) (b | b) h
    · exact absurd h not_adj_inl
    · simp [oldV]
    · simp [oldV]
    · exact absurd h not_adj_inr
  two := by
    rintro (w | w) hw y₁ y₂ y₃ h₁ h₂ h₃
    · exact absurd trivial hw
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    rcases y₁ with a₁ | a₁
    swap
    · exact absurd h₁ not_adj_inr
    rcases y₂ with a₂ | a₂
    swap
    · exact absurd h₂ not_adj_inr
    rcases y₃ with a₃ | a₃
    swap
    · exact absurd h₃ not_adj_inr
    rcases (neighbors_mid g a₁).1 h₁.symm with rfl | rfl <;>
      rcases (neighbors_mid g a₂).1 h₂.symm with rfl | rfl <;>
      rcases (neighbors_mid g a₃).1 h₃.symm with rfl | rfl <;> simp
  stab_root := by
    ext g
    rw [MulAction.mem_stabilizer_iff, rootV, smul_mkO, Sum.inl.injEq, eq_comm, mkO_eq,
      Subgroup.mem_subgroupOf]
    simp
  stab_mid := by
    ext g
    rw [MulAction.mem_stabilizer_iff, midV, smul_mkD, Sum.inr.injEq, eq_comm, mkD_eq,
      Subgroup.mem_subgroupOf]
    simp
  flag := by
    rintro (y | y) (w | w) hy h
    · exact absurd h not_adj_inl
    · obtain ⟨g, rfl, rfl⟩ := h
      exact ⟨g, by rw [rootV, smul_mkO, mul_one], by rw [midV, smul_mkD, mul_one]⟩
    · exact absurd hy id
    · exact absurd hy id


theorem coloring_by_lattices : T1Statement :=
  T1Statement_of_arithmeticTree via_lattices

#print axioms via_lattices
#print axioms coloring_by_lattices
end KSProbe.BT.Independent
