module
public import OptimalFamily
public import Uniform
@[expose] public section

/-! A consequence for fixed families. The additive constant below can
depend on all the groups, but it works simultaneously for every d ≥ 2. -/
open HomotopyTypes Layers Filter Topology VertexCost
namespace SingleSlot
noncomputable section
variable {I : Type} [Fintype I] [Nontrivial I] (G : I → Type) [∀ i, AddCommGroup (G i)]
  [∀ i, Finite (G i)] {d n : ℕ}

def minimum (d : ℕ) := sInf {n | overlap G d (diameter G) n}

omit [Nontrivial I] in
theorem vertex_floor (i : I) (h : overlap G d (diameter G) n) : d+1 ≤ n ∧ ordinary d (G i) ≤ n := by
  obtain ⟨Z,hz,_⟩ := h
  obtain ⟨a,b,c,f,g,_,r,u,_⟩ := hz i
  refine ⟨?_,Nat.sInf_le (s:={n | admits d (G i) n}) (tree_admits (G i) ⟨Z i,⟨a,b,f,g⟩,c,r,u⟩)⟩
  obtain ⟨F,_,he⟩ := g
  simpa only [he,Fintype.card_fin] using F.card_le_univ

theorem overhead : ∃ C : ℕ, ∀ d : ℕ, 2 ≤ d →
    (∀ n, d+C ≤ n → overlap G d (diameter G) n) ∧
    overlap G d (diameter G) (minimum G d) ∧
    d+1 ≤ minimum G d ∧ minimum G d ≤ d+C := by
  obtain ⟨T,_,_,ht⟩ := common_target G (k:=diameter G) le_rfl
  obtain ⟨C,hC⟩ := simultaneous_offset T G ht
  refine ⟨C,fun d hd => ?_⟩
  have he (n) (hn : d+C ≤ n) : overlap G d (diameter G) n := by
    obtain ⟨Y,e,hj⟩ := hC d hd n hn
    refine ⟨diagonalTree Y e,hj.targets,fun i => ?_⟩
    rw [hj.intersection]
    exact hj.deficit _
  have hm : overlap G d (diameter G) (minimum G d) :=
    Nat.sInf_mem (s:={n | overlap G d (diameter G) n}) ⟨_,he _ le_rfl⟩
  exact ⟨he,hm,(vertex_floor G (Classical.arbitrary I) hm).1,
    Nat.sInf_le (s:={n | overlap G d (diameter G) n}) (he _ le_rfl)⟩

theorem scale (C : ℕ) : Tendsto (fun d : ℕ => 1 + (C:ℝ)/d) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).add
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)) (a:=(C:ℝ)))

theorem vertex_ratio : Tendsto (fun d : ℕ => (minimum G d:ℝ)/d) atTop (𝓝 1) := by
  obtain ⟨C,hC⟩ := overhead G
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (scale C)
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    exact (one_le_div hp).mpr (by exact_mod_cast (Nat.le_succ d).trans (hC d hd).2.2.1)
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hh : (minimum G d:ℝ) ≤ d+C := by exact_mod_cast (hC d hd).2.2.2
  simpa [add_div,hp.ne'] using div_le_div_of_nonneg_right hh hp.le

theorem fixed_family_limit (i : I) [Nontrivial (G i)] :
    Tendsto (fun d : ℕ => (minimum G d:ℝ)/(alpha d (G i)*d)) atTop (𝓝 1) := by
  obtain ⟨C,hC⟩ := overhead G
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' loss_limit (vertex_ratio G)
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have hb := (vertex_floor G i (hC d hd).2.1).2
    have ha := alpha_ge (G i) d
    refine (two_sided (G i) hd false).1.trans ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)
  filter_upwards [eventually_ge_atTop 2] with d hd
  exact div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast (show 0 < d by omega))
    (le_mul_of_one_le_left (by positivity) (alpha_ge (G i) d))
end
end SingleSlot
#print axioms SingleSlot.overhead
#print axioms SingleSlot.vertex_ratio
#print axioms SingleSlot.fixed_family_limit
