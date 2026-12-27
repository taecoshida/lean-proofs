import Duo

/-! Base 2_4_2 of Appendix B and a kernel-checked elimination order. -/
namespace HexMin
set_option maxRecDepth 40000
set_option maxHeartbeats 2200000
namespace Base24
def B1 : List (List Nat × Int) := [
  ([0,0,4],1),
  ([0,0,5],1),
  ([0,4,1],1),
  ([0,4,4],-1),
  ([0,5,1],1),
  ([0,5,5],-1),
  ([1,1,4],1),
  ([1,1,5],1),
  ([1,4,0],1),
  ([1,4,5],-1),
  ([1,5,0],1),
  ([1,5,4],-1),
  ([3,4,4],1),
  ([3,4,5],-1),
  ([3,5,4],-1),
  ([3,5,5],1),
  ([4,0,0],1),
  ([4,0,5],-1),
  ([4,1,1],1),
  ([4,1,4],-1),
  ([4,4,0],-1),
  ([4,4,5],1),
  ([4,5,1],-1),
  ([4,5,4],1),
  ([5,0,0],1),
  ([5,0,4],-1),
  ([5,1,1],1),
  ([5,1,5],-1),
  ([5,4,1],-1),
  ([5,4,5],1),
  ([5,5,0],-1),
  ([5,5,4],1)]
def B2 : List (List Nat × Int) := [
  ([0,0,0],-1),
  ([0,0,1],-1),
  ([0,0,2],-1),
  ([0,0,3],-1),
  ([0,1,1],-1),
  ([0,1,3],1),
  ([0,2,0],1),
  ([0,2,1],-1),
  ([0,3,1],-1),
  ([0,3,2],1),
  ([1,0,0],-1),
  ([1,0,2],1),
  ([1,1,0],-1),
  ([1,1,1],-1),
  ([1,1,2],-1),
  ([1,1,3],-1),
  ([1,2,0],-1),
  ([1,2,5],1),
  ([1,3,0],-1),
  ([1,3,1],1),
  ([1,3,3],1),
  ([1,3,5],-1),
  ([2,0,0],-1),
  ([2,0,3],1),
  ([2,1,0],1),
  ([2,1,1],-1),
  ([2,2,1],1),
  ([2,2,4],-1),
  ([2,3,3],-1),
  ([2,3,4],1),
  ([3,0,0],-1),
  ([3,0,1],1),
  ([3,1,1],-1),
  ([3,1,2],1),
  ([3,2,2],-1),
  ([3,2,3],1),
  ([3,3,0],1),
  ([3,3,3],-1),
  ([4,2,4],1),
  ([4,2,5],-1),
  ([4,3,3],1),
  ([4,3,4],-1),
  ([4,5,3],-1),
  ([4,5,5],1),
  ([5,2,2],1),
  ([5,2,3],-1),
  ([5,3,2],-1),
  ([5,3,5],1),
  ([5,5,3],1),
  ([5,5,5],-1)]
def BO : List (Nat × List Nat) := [
  (1,[2,2,4]),
  (2,[2,2,1]),
  (0,[0,2,1]),
  (2,[0,2,0]),
  (1,[0,0,0]),
  (0,[1,2,0]),
  (2,[1,2,5]),
  (1,[2,1,1]),
  (2,[2,1,0]),
  (0,[1,1,0]),
  (1,[2,0,0]),
  (2,[2,0,3]),
  (0,[0,0,3]),
  (1,[0,1,3]),
  (2,[0,1,1]),
  (0,[1,1,3]),
  (1,[1,3,3]),
  (1,[2,3,3]),
  (2,[3,4,4]),
  (0,[0,4,4]),
  (1,[0,0,4]),
  (2,[0,4,1]),
  (1,[3,5,4]),
  (1,[3,5,5]),
  (0,[4,2,4]),
  (0,[4,2,5]),
  (0,[4,3,4]),
  (2,[4,3,3]),
  (0,[3,3,3]),
  (1,[3,2,3]),
  (2,[3,2,2]),
  (1,[3,1,2]),
  (0,[1,1,2]),
  (1,[1,0,2]),
  (0,[0,0,2]),
  (1,[0,3,2]),
  (2,[0,3,1]),
  (2,[1,0,0]),
  (0,[1,3,1]),
  (1,[1,1,1]),
  (2,[3,1,1]),
  (1,[3,0,1]),
  (0,[0,0,1]),
  (2,[3,0,0]),
  (1,[3,3,0]),
  (0,[1,3,0]),
  (2,[1,3,5]),
  (1,[4,5,3]),
  (0,[5,0,4]),
  (2,[5,0,0]),
  (0,[5,2,2]),
  (0,[5,2,3]),
  (0,[5,3,2]),
  (0,[5,3,5]),
  (0,[5,4,1]),
  (1,[5,1,1]),
  (2,[5,1,5]),
  (0,[1,1,5]),
  (1,[1,4,5]),
  (2,[1,4,0]),
  (0,[4,4,0]),
  (1,[4,0,0]),
  (2,[4,0,5]),
  (0,[0,0,5]),
  (1,[0,5,5]),
  (2,[0,5,1]),
  (2,[4,4,5]),
  (0,[4,5,1]),
  (1,[4,1,1]),
  (2,[4,1,4]),
  (0,[1,1,4]),
  (1,[1,5,4]),
  (2,[1,5,0]),
  (1,[4,5,4]),
  (1,[4,5,5]),
  (0,[5,4,5]),
  (0,[5,5,0]),
  (0,[5,5,3]),
  (0,[5,5,4]),
  (0,[5,5,5])]
theorem base_bd : bdOk 6 B1 = true ∧ bdOk 6 B2 = true := by decide +kernel
theorem base_ls : lsOk 6 2 B1 = true ∧ lsOk 6 (-4) B2 = true := by decide +kernel
theorem base_dj : (B1.all fun a => look B2 a.1 == 0) = true := by decide +kernel
theorem base_force : ∃ R, forceOk 6 nsp (B1.map (·.1) ++ B2.map (·.1)) BO [[3,4,5],[2,3,4]] = some R ∧
    ((B1.map (·.1) ++ B2.map (·.1)).all fun p => R.contains p) = true :=
  ⟨(forceOk 6 nsp (B1.map (·.1) ++ B2.map (·.1)) BO [[3,4,5],[2,3,4]]).getD [], by decide +kernel, by decide +kernel⟩

theorem base_good : Duo 6 2 4 (tf B1) (tf B2) 3 4 5 2 3 4 where
  bd1 := fun _ _ _ h => bdOk_bd base_bd.1 h
  bd2 := fun _ _ _ h => bdOk_bd base_bd.2 h
  v1 := fun _ _ _ => bdOk_val base_bd.1 _
  v2 := fun _ _ _ => bdOk_val base_bd.2 _
  dj := by
    intro x y z
    by_cases h : look B1 [x,y,z] = 0
    · exact .inl h
    · have hm := look_mem h
      simp only [List.mem_map] at hm
      obtain ⟨a, ha, hk⟩ := hm
      have := (List.all_eq_true.1 base_dj) a ha
      rw [hk] at this; exact .inr (show look B2 [x,y,z] = 0 by simpa using this)
  s1 := lsOk_sums (by decide) base_bd.1 base_ls.1
  s2 := lsOk_sums (by decide) base_bd.2 base_ls.2
  t1 := by decide +kernel
  t2 := by decide +kernel
  rigid := by
    intro h hs hX hY hZ h1 h2
    obtain ⟨R, hR, hcov⟩ := base_force
    have key := force_sound (q := 6) (S := B1.map (·.1) ++ B2.map (·.1)) (ap h)
      (by intro p hp
          match p, hp with
          | [x,y,z], hp =>
            rcases hs x y z hp with h | h
            · exact List.mem_append_left _ (look_mem h)
            · exact List.mem_append_right _ (look_mem h))
      (by intro i p hok _
          match i, p, hok with
          | 0, [x,y,z], hok => exact hX y z (of_decide_eq_true hok)
          | 1, [x,y,z], hok => exact hY x z (of_decide_eq_true hok)
          | 2, [x,y,z], hok => exact hZ x y (of_decide_eq_true hok))
      BO _ R (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                 rcases hp with rfl | rfl
                 · exact h1
                 · exact h2) hR
    intro x y z
    apply Classical.byContradiction; intro hne
    have hm : [x,y,z] ∈ B1.map (·.1) ++ B2.map (·.1) := by
      rcases hs x y z hne with h | h
      · exact List.mem_append_left _ (look_mem h)
      · exact List.mem_append_right _ (look_mem h)
    exact hne (key [x,y,z] (List.contains_iff_mem.1 ((List.all_eq_true.1 hcov) _ hm)))

theorem seed : Both 2 4 := by
  refine ⟨tf B1,tf B2,3,4,5,2,3,4,3,2,3,⟨base_good,by decide,by decide,by decide,by decide +kernel⟩,?_⟩
  exact ⟨⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩,by decide +kernel⟩
end Base24
end HexMin
#print axioms HexMin.Base24.seed
