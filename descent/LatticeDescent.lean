import LocalPredecessor
open Matrix
open scoped Classical
namespace KSProbe.BT.Independent
noncomputable section


def origin : Vertex := vertex 1 (by simp)

theorem depth_ne {x y : Vertex} (h : nextTo x y) : depth x ≠ depth y := by
  obtain ⟨A,ha,rfl,he,hp⟩ := normalized x
  obtain ⟨i,rfl⟩ := (next_iff ha hp y).mp h
  rcases level_change ha i with ⟨_,hl⟩|⟨_,hl⟩ <;> omega

theorem decreases {x : Vertex} (h : x ≠ origin) :
    ∃ y, nextTo x y ∧ depth y < depth x := by
  obtain ⟨A,ha,rfl,he,hp⟩ := normalized x
  have hn : ¬IsUnit A.det := by
    intro hu
    exact h (vertex_eq.mpr (by simpa using Same.change 1 hu))
  obtain ⟨i,hi,_⟩ := prev hp hn
  refine ⟨_,(next_iff ha hp _).mpr ⟨i,rfl⟩,?_⟩
  rw [he]
  exact ((level_change ha i).resolve_right (fun hh => hh.1 hi)).2

theorem only_lower {x y z : Vertex} (hy : nextTo x y) (hz : nextTo x z)
    (h₁ : depth y < depth x) (h₂ : depth z < depth x) : y = z := by
  obtain ⟨A,ha,rfl,he,hp⟩ := normalized x
  obtain ⟨i,rfl⟩ := (next_iff ha hp _).mp hy
  obtain ⟨j,rfl⟩ := (next_iff ha hp _).mp hz
  have hn : ¬IsUnit A.det := fun hu => by have := unit_val hu; omega
  obtain ⟨s,_,hs⟩ := prev hp hn
  have hi := ((level_change ha i).resolve_right (fun hh => by have := hh.2; omega)).1
  have hj := ((level_change ha j).resolve_right (fun hh => by have := hh.2; omega)).1
  rw [hs i hi,hs j hj]

theorem by_lattices (T : SimpleGraph Vertex) (ht : ∀ x y, T.Adj x y ↔ nextTo x y) :
    T.IsTree := by
  apply isTree_of_height depth origin
  · exact fun x y h => depth_ne ((ht x y).mp h)
  · intro x h
    obtain ⟨y,hy,hl⟩ := decreases h
    exact ⟨_,(ht _ _).mpr hy,hl⟩
  exact fun _ _ _ hy hz => only_lower ((ht _ _).mp hy) ((ht _ _).mp hz)

#print axioms by_lattices
end
end KSProbe.BT.Independent
