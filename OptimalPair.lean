module
public import BooleanPaths
public import Meet
@[expose] public section

/-! Arbitrary pairs of finite abelian groups. No relation between
the groups is assumed, and the endpoint trees are chosen together. -/
open Finset HomotopyTypes Layers Filter
namespace SingleSlot
noncomputable section
variable {n d : ℕ}
variable (A H : Type) [AddCommGroup A] [AddCommGroup H] [Finite A] [Finite H]

def cubeAt (d n : ℕ) : Prop :=
  ∃ (Z : (Fin (dist A H) → Bool) → Faces n)
    (B : Finset (Finset (Fin n))) (f : Fin (dist A H) → Bool → Finset (Fin n)),
    Cube Z B f d ∧ (∀ u, RealizesTree d (Z u) (Homology (Z u) d)) ∧
    RealizesTree d (Z (fun _ => false)) A ∧ RealizesTree d (Z (fun _ => true)) H ∧
    ∀ u v, (extra d (Z u) (Z v)).card = (different u v).card ∧
      (∃ w : ℕ → Fin (dist A H) → Bool, w 0 = u ∧ w (different u v).card = v ∧
        walk d (different u v).card (Z ∘ w)) ∧
      ∀ m (Y : ℕ → Faces n), Y 0 = Z u → Y m = Z v → walk d m Y → (different u v).card ≤ m

theorem arbitrary_pair (hd : 2 ≤ d) :
    ∀ᶠ n : ℕ in atTop, solved (Fin n) d A H ∧ cubeAt A H d n := by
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
  filter_upwards [@simultaneous Bool _ _ (dist A H) d T _ _ G ag fg hd ht] with n hn
  obtain ⟨Y,e,⟨j,_,tr⟩⟩ := hn
  have hc := cube j
  exact ⟨path j (tr false) (tr true),
    filled Y e,tops d Y,fun i b => e (i,b),hc,j.trees,tr false,tr true,
    fun u v => ⟨cube_extra hc u v,cube_distance hc u v⟩⟩

def achievable (d k : ℕ) : Prop :=
  ∃ (n : ℕ) (Z : ℕ → Faces n), walk d k Z ∧ RealizesTree d (Z 0) A ∧
    RealizesTree d (Z k) H ∧ ∀ i, i ≤ k → RealizesTree d (Z i) (Homology (Z i) d)

theorem exact_distance (hd : 2 ≤ d) :
    IsLeast {k | achievable A H d k} (dist A H) := by
  constructor
  · obtain ⟨n,⟨Z,hw,h₀,h₁,ht,_⟩,_⟩ := (arbitrary_pair A H hd).exists
    exact ⟨n,Z,hw,h₀,h₁,fun i _ => ht i⟩
  · rintro k ⟨n,Z,hw,h₀,h₁,_⟩
    exact shortest hw h₀.2.2.2.2.2.2.2.1.some h₁.2.2.2.2.2.2.2.1.some
end
end SingleSlot
#print axioms SingleSlot.arbitrary_pair
#print axioms SingleSlot.exact_distance
