import LatticeGraph
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


open SimpleGraph

def height (x : Vertex) := vh (.inl (phi.symm x)) / 2
def base := phi ((1:Gam):Old)

theorem height_mk (g : Gam) : height (phi (g:Old)) = ht g := by
  rw [height,Equiv.symm_apply_apply,vh_old]
  omega

theorem source (x : Vertex) : ∃ g : Gam, x = phi (g:Old) := by
  obtain ⟨a,rfl⟩ := phi.surjective x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨g,rfl⟩

theorem adjacent (g : Gam) (y : Vertex) :
    tree.Adj (phi (g:Old)) y ↔ ∃ i, y = phi ((g * RdG i : Gam):Old) := by
  obtain ⟨b,rfl⟩ := phi.surjective y
  change nextTo _ _ ↔ _
  simp only [neighbor_iff,joined_iff,Equiv.apply_eq_iff_eq]

theorem trivial_class (g : Gam) : phi (g:Old) = base ↔ ht g = 0 := by
  rw [base,Equiv.apply_eq_iff_eq,eq_comm,mkO_eq,inv_one,one_mul,ht_eq_zero_iff]

theorem lattice_tree : tree.IsTree := by
  apply isTree_of_height height base
  · intro x y hx
    obtain ⟨g,rfl⟩ := source x
    obtain ⟨i,rfl⟩ := (adjacent _ _).mp hx
    rw [height_mk,height_mk]
    exact Ne.symm (ht_mul_Rd_ne g i)
  · intro x hx
    obtain ⟨g,rfl⟩ := source x
    cases h : ht g with
    | zero => exact (hx ((trivial_class g).mpr h)).elim
    | succ k =>
      obtain ⟨i,hi,_⟩ := height_claim g k h
      exact ⟨_,step g i,by rw [height_mk,height_mk,h,hi];omega⟩
  intro x y z hy hz hl hl'
  obtain ⟨g,rfl⟩ := source x
  obtain ⟨i,rfl⟩ := (adjacent _ _).mp hy
  obtain ⟨j,rfl⟩ := (adjacent _ _).mp hz
  rw [height_mk,height_mk] at hl hl'
  cases h : ht g with
  | zero => omega
  | succ k =>
    obtain ⟨s,_,hu⟩ := height_claim g k h
    have he : i = s := by by_contra hn;have := hu i hn;omega
    have he' : j = s := by by_contra hn;have := hu j hn;omega
    rw [he,he']

theorem sphere_distance (x : Vertex) : tree.dist base x = height x := by
  induction x using WellFounded.induction (measure height).wf with
  | h x ih =>
    obtain ⟨g,rfl⟩ := source x
    cases h : ht g with
    | zero =>
      rw [(trivial_class g).mpr h,dist_self]
      exact (by rw [base,height_mk];exact ((ht_eq_zero_iff _).mpr Octa.one_mem).symm)
    | succ k =>
      obtain ⟨i,hi,_⟩ := height_claim g k h
      have hz := ih (phi ((g * RdG i:Gam):Old)) (show height _ < height _ by
        rw [height_mk,height_mk,hi,h];omega)
      rw [height_mk,hi] at hz
      have hlo : ∀ u v, tree.Adj u v → height v ≤ height u + 1 := by
        intro u v hu
        obtain ⟨a,rfl⟩ := source u
        obtain ⟨j,rfl⟩ := (adjacent _ _).mp hu
        rw [height_mk,height_mk]
        exact ht_mul_Rd_le a j
      have lower (v : Vertex) : height v ≤ tree.dist base v := by
        induction v using WellFounded.induction (measure fun w => tree.dist base w).wf with
        | h v ih' =>
          by_cases h' : v = base
          · rw [h',dist_self,base,height_mk]
            exact ((ht_eq_zero_iff _).mpr Octa.one_mem).le
          obtain ⟨w,hw,hd⟩ := exists_parent lattice_tree base h'
          have hw' := ih' w (show tree.dist base w < tree.dist base v by omega)
          have := hlo w v hw.symm
          omega
      have hh := lower (phi (g:Old))
      rw [height_mk,h] at hh ⊢
      rcases lattice_tree.dist_eq_dist_add_one_of_adj base (step g i) with h'|h' <;> omega

#print axioms lattice_tree
#print axioms sphere_distance
end
end KSProbe.BT
