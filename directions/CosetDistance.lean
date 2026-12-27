import PHYSICS_NOGO_C01_LEAN_R2_MAIN
/-! The intrinsic graph distance and the failed choice of the initial color. -/
open SimpleGraph
namespace KSProbe.Axes

theorem adjacent {x y : CV} (e : cosetGraph.Adj x y) :
    vh x = vh y + 1 ∨ vh y = vh x + 1 := by
  have aux (g : Gam) : vh (.inl (g : Gam ⧸ OG)) = vh (.inr (g : Gam ⧸ DG)) + 1 ∨
      vh (.inr (g : Gam ⧸ DG)) = vh (.inl (g : Gam ⧸ OG)) + 1 := by
    rw [vh_old,vh_mid]
    rcases ht_z_cases g with h|h <;> omega
  cases x <;> cases y
  · exact absurd e not_adj_inl
  · obtain ⟨g,rfl,rfl⟩ := e
    exact aux g
  · obtain ⟨g,rfl,rfl⟩ := e
    exact (aux g).symm
  · exact absurd e not_adj_inr

theorem root_zero : vh rootV = 0 := by
  have h := (ht_eq_zero_iff 1).mpr (show ((1 : Gam) : SO3) ∈ Octa from Octa.one_mem)
  rw [rootV,vh_old,h,mul_zero]

theorem height_le (v : CV) : vh v ≤ cosetGraph.dist rootV v := by
  induction v using WellFounded.induction (measure fun u => cosetGraph.dist rootV u).wf with
  | h v ih =>
    by_cases he : v = rootV
    · rw [he,root_zero]; exact Nat.zero_le _
    obtain ⟨u,h,hu⟩ := exists_parent cosetGraph_isTree rootV he
    have hh := ih u (show cosetGraph.dist rootV u < cosetGraph.dist rootV v by omega)
    rcases adjacent h with ha|ha <;> omega

theorem distance (v : CV) : cosetGraph.dist rootV v = vh v := by
  induction v using WellFounded.induction (measure vh).wf with
  | h v ih =>
    by_cases he : v = rootV
    · rw [he,root_zero,dist_self]
    obtain ⟨u,h,hu⟩ := exists_lower v he
    have hh := ih u hu
    have hl := height_le v
    rcases cosetGraph_isTree.dist_eq_dist_add_one_of_adj rootV h with h'|h' <;> omega

theorem distance_old (g : Gam) :
    cosetGraph.dist rootV (.inl (g : Gam ⧸ OG)) = 2 * ht g := distance _

theorem bad_midpoint :
    ∃ f, IsKS Dih f ∧ (∀ i, f (sK 0 i) = true) ∧ f z = false ∧
      (∀ i, f (z * sK 0 i) = false) ∧
      ¬ ∃ g, IsKS Octa g ∧ ∀ i, g (sK 0 i) = f (sK 0 i) := by
  obtain ⟨f,hf,h⟩ := lemma_4_8 (fun _ => true)
  have hsum (i) : (f z).toNat + (f (sK 0 i)).toNat + (f (z * sK 0 i)).toNat = 1 := by
    have e := (tableD.isKS_iff f).mp hf none (some (false,i)) (some (true,i))
    rw [invD_none,invD_s,invD_zs] at e
    exact e rfl
  have both (i) : f z = false ∧ f (z * sK 0 i) = false := by
    have e := hsum i
    rw [h] at e
    cases h₁ : f z <;> cases h₂ : f (z * sK 0 i) <;> simp_all
  refine ⟨f,hf,h,(both 0).1,fun i => (both i).2,?_⟩
  rintro ⟨g,hg,h'⟩
  obtain ⟨i,hi⟩ := lemma_4_6 g hg 0
  rw [h',h] at hi
  contradiction

end KSProbe.Axes
#print axioms KSProbe.Axes.distance
#print axioms KSProbe.Axes.distance_old
#print axioms KSProbe.Axes.bad_midpoint
