module
public import ProfileDistance
@[expose] public section


/-! Every one-face replacement path bounds the actual group distance.
If equality holds at the endpoints, it holds on each subpath. -/
open HomotopyTypes Finset FaceExchange
namespace Layers
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {d m : ℕ} {Z : ℕ → Set (Finset V)}

def adjacent (d : ℕ) (X Y : Set (Finset V)) := (extra d X Y).card = 1 ∧ (extra d Y X).card = 1

def walk (d m : ℕ) (Z : ℕ → Set (Finset V)) :=
  (∀ i, i ≤ m → full d (Z i)) ∧ ∀ i, i < m → adjacent d (Z i) (Z (i+1))

theorem layer_step (h : walk d m Z) :
    stepBound (fun j i => atIndex (Homology (Z j) d) i) m := by
  intro j hj i
  have : Fact i.1.val.Prime := ⟨i.1.property⟩
  obtain ⟨h1,h2⟩ := h.2 j hj
  have a := face_difference (h.1 _ (Nat.succ_le_of_lt hj)) (h.1 j hj.le) i.1.val i.2
  have b := face_difference (h.1 j hj.le) (h.1 _ (Nat.succ_le_of_lt hj)) i.1.val i.2
  rw [h2] at a; rw [h1] at b
  exact ⟨a,b⟩

theorem walking_bound (h : walk d m Z) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    dist (Homology (Z i) d) (Homology (Z j) d) ≤ j-i := by
  apply dist_le
  exact fun l => (pathBound (layer_step h) hij hj l).symm

theorem walk_faces (h : walk d m Z) : (extra d (Z 0) (Z m)).card ≤ m := by
  induction m with
  | zero => simp [extra]
  | succ n ih =>
    have hh := ih ⟨fun i hi => h.1 i (by omega),fun i hi => h.2 i (by omega)⟩
    have hu : extra d (Z 0) (Z (n+1)) ⊆ extra d (Z 0) (Z n) ∪ extra d (Z n) (Z (n+1)) := by
      intro F
      simp only [extra,mem_sdiff,mem_union]
      tauto
    exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add hh (h.2 n (by omega)).1.le))

theorem sharp_subpaths (h : walk d m Z) [Finite (Homology (Z 0) d)] [Finite (Homology (Z m) d)]
    (he : dist (Homology (Z 0) d) (Homology (Z m) d) = m) :
    ∀ i j, i ≤ j → j ≤ m → dist (Homology (Z i) d) (Homology (Z j) d) = j-i := by
  let u := fun j i => atIndex (Homology (Z j) d) i
  obtain ⟨a,ha⟩ := attained (G:=Homology (Z 0) d) (H:=Homology (Z m) d)
  rw [he] at ha
  change gap (u 0 a) (u m a) = m at ha
  have hend : u m a = u 0 a + m ∨ u 0 a = u m a + m := by unfold gap at ha; omega
  obtain ⟨b,hb⟩ := geodesic (u:=u) (layer_step h) ⟨a,hend⟩
  intro i j hij hj
  obtain ⟨h1,h2⟩ := hb i j hij hj
  let S := Set.range (fun l => gap (u i l) (u j l))
  have hs : BddAbove S := by
    refine ⟨j-i,?_⟩
    rintro _ ⟨l,rfl⟩
    have := h2 l
    dsimp only [gap]; omega
  have hmem : j-i ∈ S := by refine ⟨b,?_⟩; dsimp only [gap]; omega
  exact le_antisymm (walking_bound h hij hj) (le_csSup hs hmem)

end
end Layers
#print axioms Layers.walking_bound
#print axioms Layers.walk_faces
#print axioms Layers.sharp_subpaths
