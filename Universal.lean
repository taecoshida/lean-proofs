module

public import Mesh

@[expose] public section

/-!
Small fundamental chains on the standard simplices, compatible with faces.
They are constructed by filling the alternating sum of the already chosen
face chains. A second filling gives a coherent homotopy to the identity.
-/
namespace VChain.Sing
noncomputable section
open VChain.Frame Convexity
variable {k : ℕ} {r : ℝ}

def altern (k : ℕ) : Group (Dm k) →ₗ[ℤ] Group (Dm (k+1)) :=
  ∑ i : Fin (k+1), sign i • move (faceMap i)

theorem altern_apply (z : Group (Dm k)) :
    altern k z = ∑ i : Fin (k+1), sign i • move (faceMap i) z := by
  simp [altern,LinearMap.sum_apply]

theorem altern_twice (z : Group (Dm k)) :
    altern (k+1) (altern k z) = 0 := by
  rw [altern_apply]
  simp only [altern_apply,map_sum,map_smul,move_comp,Finset.smul_sum]
  exact cancel (fun a => move a z)

theorem altern_bd (z : Group (Dm k)) :
    bd _ (altern k z) = altern k (bd _ z) := by
  simp only [altern_apply,map_sum,map_smul,move_bd]

def fundamental (k : ℕ) : Group (Dm k) := atom (ContinuousMap.id (Dm k))

theorem fundamental_mem (k : ℕ) : fundamental k ∈ allCh (Dm k) k :=
  atom_mem (Set.mem_univ _)

theorem fundamental_bd (k : ℕ) :
    bd _ (fundamental (k+1)) = altern k (fundamental k) := by
  simp only [fundamental,bd_atom,altern_apply,move_atom]
  rfl

theorem altern_ch {z : Group (Dm k)} {m : ℕ} (h : z ∈ allCh (Dm k) m) :
    altern k z ∈ allCh (Dm (k+1)) m := by
  rw [altern_apply]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (move_ch _ (fun _ _ => Set.mem_univ _) h)

theorem altern_mesh {z : Group (Dm k)} {m : ℕ}
    (h : z ∈ (sing (Dm k)).ch (mesh _ r) m) :
    altern k z ∈ (sing (Dm (k+1))).ch (mesh _ r) m := by
  rw [altern_apply]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ ((mesh_map _ (face_dist i) le_rfl).maps h)

structure Piece (r : ℝ) (k : ℕ) where
  b : Group (Dm k)
  h : Group (Dm k)
  small : b ∈ (sing (Dm k)).ch (mesh _ r) k
  graded : h ∈ allCh (Dm k) (k+1)
  closed : bd _ (altern k b) = 0
  coherent : bd _ (altern k h) = altern k (fundamental k) - altern k b

def start (r : ℝ) : Piece r 0 where
  b := fundamental 0
  h := 0
  small := atom_mem (by
    rw [void_eq (ContinuousMap.id (Dm 0))]
    exact mesh_nil _ _)
  graded := Submodule.zero_mem _
  closed := by rw [altern_bd,fundamental,bd_zero,map_zero]
  coherent := by rw [sub_self,map_zero,map_zero]

theorem advance (hr : 0 < r) (p : Piece r k) :
    ∃ q : Piece r (k+1), bd _ q.b = altern k p.b ∧
      bd _ q.h = fundamental (k+1) - q.b - altern k p.h := by
  let a : Dm (k+1) := StdSimplex.single 0
  obtain ⟨b,hb,eb⟩ := mesh_fills a hr (altern_mesh p.small) p.closed
  change bd _ b = _ at eb
  let _ := dm_contract a
  have hy : fundamental (k+1) - b - altern k p.h ∈ allCh (Dm (k+1)) (k+1) :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (fundamental_mem _) (inc (Set.subset_univ _) hb))
      (altern_ch p.graded)
  have ey : bd _ (fundamental (k+1) - b - altern k p.h) = 0 := by
    rw [map_sub,map_sub,fundamental_bd,eb,p.coherent,sub_self]
  obtain ⟨h,hh,eh⟩ := all_fills _ hy ey
  change bd _ h = _ at eh
  refine ⟨⟨b,h,hb,hh,?_,?_⟩,eb,eh⟩
  · rw [altern_bd,eb,altern_twice]
  · rw [altern_bd,eh,map_sub,map_sub,altern_twice,sub_zero]

def pieces (hr : 0 < r) : ∀ k : ℕ, Piece r k
  | 0 => start r
  | k+1 => (advance hr (pieces hr k)).choose

theorem pieces_step (hr : 0 < r) (k : ℕ) :
    bd _ (pieces hr (k+1)).b = altern k (pieces hr k).b ∧
    bd _ (pieces hr (k+1)).h =
      fundamental (k+1) - (pieces hr (k+1)).b - altern k (pieces hr k).h :=
  (advance hr (pieces hr k)).choose_spec

end
end VChain.Sing
#print axioms VChain.Sing.pieces_step
