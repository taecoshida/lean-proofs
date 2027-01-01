module
public import TrackReduction
@[expose] public section

/-! Arbitrary pairs of finite abelian groups. No relation between
the groups is assumed, and the endpoint trees are chosen together. -/
open Finset HomotopyTypes HomotopyTypes.Blocks Layers Filter
namespace SingleSlot.Quantitative
noncomputable section
variable {n d : ℕ}
variable (A H : Type) [AddCommGroup A] [AddCommGroup H] [Finite A] [Finite H]

theorem fixed_pair (hc : OnTracks Bool) (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hsize : 1 + (dist A H:ℝ) + (logSize A + logSize H) ≤
      Registers.constant 2 * (n-2).choose d) :
    solved (Fin n) d A H ∧ cubeAt A H d n := by
  let G : Bool → Type := Bool.rec A H
  let ag : ∀ i, AddCommGroup (G i) := Bool.rec (motive:=fun i => AddCommGroup (G i))
    (inferInstanceAs (AddCommGroup A)) (inferInstanceAs (AddCommGroup H))
  let fg : ∀ i, Finite (G i) := Bool.rec (motive:=fun i => Finite (G i))
    (inferInstanceAs (Finite A)) (inferInstanceAs (Finite H))
  have hh : ∀ (i j : Bool) (p : Nat.Primes) t, @profile (G i) (ag i) p t ≤ @profile (G j) (ag j) p t + dist A H := by
    intro i j p t
    cases i <;> cases j
    · exact Nat.le_add_right _ _
    · exact (gap_at (A:=A) (H:=H) p t).1
    · exact (gap_at (A:=A) (H:=H) p t).2
    · exact Nat.le_add_right _ _
  obtain ⟨T,_,_,ht⟩ := @meet_group Bool (dist A H) _ _ G ag fg hh
  have hb : budget G (dist A H) ≤ Registers.constant (Fintype.card Bool) * (n-2).choose d := by
    rw [budget,Fintype.sum_bool,Fintype.card_bool,add_comm (logSize _)]
    exact hsize
  obtain ⟨Y,e,⟨j,_,tr⟩⟩ := @from_tracks Bool _ n d (dist A H) T _ _ G ag fg hc hd hn hb ht
  have hc := cube j
  exact ⟨path j (tr false) (tr true),
    filled Y e,tops d Y,fun i b => e (i,b),hc,j.trees,tr false,tr true,
    fun u v => ⟨cube_extra hc u v,cube_distance hc u v⟩⟩

#print axioms fixed_pair
end
end SingleSlot.Quantitative
