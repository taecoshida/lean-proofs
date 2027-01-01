module
public import CyclicEndpoint
public import TreeCube
@[expose] public section

/-! An unconditional optimal exchange theorem for a product of cyclic
groups with a common prime divisor versus an acyclic tree. -/
open HomotopyTypes HomotopyTypes.Blocks Finset
namespace Layers
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {d r : ℕ} {m : Fin r → ℕ}

def Optimal (V : Type) [LinearOrder V] [Fintype V] (d : ℕ) (m : Fin r → ℕ) :=
  ∃ Z : ℕ → Set (Finset V), walk d r Z ∧
    RealizesTree d (Z 0) (∀ i, ZMod (m i)) ∧
    Subsingleton (Homology (Z r) d) ∧
    (∀ i, ∃ u : Fin r → Bool, RealizesTree d (Z i) (groupAt m u)) ∧
    ∀ i j, i ≤ j → j ≤ r → dist (Homology (Z i) d) (Homology (Z j) d) = j-i

theorem optimal_of_exchanges (hx : Exchanges V d m) (hm : ∀ i, 2 ≤ m i)
    (p : ℕ) [Fact p.Prime] (hp : ∀ i, p ∣ m i) : Optimal V d m := by
  have : ∀ i, NeZero (m i) := fun i => ⟨by have := hm i; omega⟩
  obtain ⟨Z,B,e,hc,hr,hs⟩ := tree_cube hx
  let u := fun _ : Fin r => false
  let v := fun _ : Fin r => true
  obtain ⟨w,h0,h1,hw⟩ := (cube_distance hc u v).1
  have he : (different u v).card = r := by simp [different,u,v]
  rw [he] at h1 hw
  let Y := Z ∘ w
  have hfirst : RealizesTree d (Y 0) (∀ i, ZMod (m i)) := by
    change RealizesTree d (Z (w 0)) _; rw [h0]; exact hs
  have hlast : RealizesTree d (Y r) (groupAt m v) := by
    change RealizesTree d (Z (w r)) _; rw [h1]; exact hr _
  obtain ⟨g⟩ := hfirst.2.2.2.2.2.2.2.1
  obtain ⟨h⟩ := hlast.2.2.2.2.2.2.2.1
  have hsub : Subsingleton (groupAt m v) :=
    ⟨fun _ _ => funext (fun i => (i.property rfl).elim)⟩
  have hl : Subsingleton (Homology (Y r) d) := h.injective.subsingleton
  have hf : Finite (Homology (Y 0) d) := Finite.of_injective g g.injective
  refine ⟨Y,hw,hfirst,hl,fun i => ⟨w i,hr _⟩,sharp_subpaths (Z:=Y) hw ?_⟩
  apply le_antisymm
  · exact (walking_bound (Z:=Y) hw (Nat.zero_le _) le_rfl).trans (Nat.sub_le _ _)
  · rw [dist_equiv g h]
    simpa only [Fintype.card_fin] using kill_lower m p hp (groupAt m v)

theorem minimal (hm : ∀ i, 2 ≤ m i) (p : ℕ) [Fact p.Prime] (hp : ∀ i, p ∣ m i)
    {Z : ℕ → Set (Finset V)} {l : ℕ} (hw : walk d l Z)
    (e : Homology (Z 0) d ≃+ (∀ i, ZMod (m i))) [Subsingleton (Homology (Z l) d)] : r ≤ l := by
  have : ∀ i, NeZero (m i) := fun i => ⟨by have := hm i; omega⟩
  have h := walking_bound hw (Nat.zero_le l) le_rfl
  rw [dist_equiv e (AddEquiv.refl _),Nat.sub_zero] at h
  simpa only [Fintype.card_fin] using (kill_lower m p hp _).trans h

theorem free_vertices (hd : 2 ≤ d) (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i) :
    ∃ n : ℕ, d+1 ≤ n ∧ Exchanges (Fin n) d m := by
  let b := ∑ i, Nat.clog 2 (m i)
  obtain ⟨p,hb,hp⟩ := Nat.exists_infinite_primes (b+13)
  refine ⟨d+12*p+1,by omega,blocks_v3 hp (by omega) (by omega) m hm ?_⟩
  have h : 1 ≤ (if d = 2 then 1 else (d-1).choose (d-2) + (d-2).choose (d-3) - 2) := by
    split
    · exact le_rfl
    have he : (d-1).choose (d-2) = d-1 := by
      have ht := Nat.choose_succ_self_right (d-2)
      rwa [show (d-2)+1 = d-1 by omega] at ht
    have hf : 0 < (d-2).choose (d-3) := Nat.choose_pos (by omega)
    omega
  exact (show b ≤ p-1 by omega).trans ((show p-1 ≤ (p-1)^2 by nlinarith).trans
    (Nat.le_mul_of_pos_right _ h))

theorem optimal_removal (hd : 2 ≤ d) (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i)
    (p : ℕ) [Fact p.Prime] (hp : ∀ i, p ∣ m i) :
    ∃ n : ℕ, d+1 ≤ n ∧ Optimal (Fin n) d m := by
  obtain ⟨n,hn,hx⟩ := free_vertices hd m hm
  exact ⟨n,hn,optimal_of_exchanges hx hm p hp⟩
end
end Layers
#print axioms Layers.minimal
#print axioms Layers.optimal_removal
