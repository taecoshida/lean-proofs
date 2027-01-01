module
public import ProfileDistance
@[expose] public section


/-! If a single prime divides all the cyclic orders, the first
layer at this prime certifies the full cost of killing the group. -/
open Module
namespace Layers
noncomputable section
variable {I : Type} [Fintype I] (m : I → ℕ)
variable (p : ℕ) [Fact p.Prime]

theorem first_layer [∀ i, NeZero (m i)] (hp : ∀ i, p ∣ m i) :
    Fintype.card I ≤ width p (∀ i, ZMod (m i)) 0 := by
  let G := ∀ i, ZMod (m i)
  let j : G →ₗ[ℤ] (I → ZMod p) :=
    { toFun := fun x i => ZMod.castHom (hp i) (ZMod p) (x i)
      map_add' := by intro x y; funext i; exact map_add (ZMod.castHom (hp i) (ZMod p)) (x i) (y i)
      map_smul' := by intro a x; funext i; exact map_zsmul (ZMod.castHom (hp i) (ZMod p)) a (x i) }
  have hs : Function.Surjective j := by
    intro y
    choose x hx using fun i => ZMod.castHom_surjective (hp i) (y i)
    exact ⟨x,funext hx⟩
  let D := level G p 0
  let f := j.comp D.subtype
  have he : (multiples p D) ≤ f.ker := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    change f ((p:ℤ) • x) = 0
    rw [map_smul]
    ext; simp [zsmul_eq_mul]
  let L := ((multiples p D).liftQ f he).toAddMonoidHom.toZModLinearMap p
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    have hm : x ∈ D := by
      refine ⟨x,?_⟩
      change ((↑(p^0:ℕ):ℤ) • x) = x
      simp
    exact ⟨ModN.mkQ p (⟨x,hm⟩ : D),rfl⟩
  have h := LinearMap.finrank_le_finrank_of_surjective hL
  rw [finrank_pi] at h
  exact h

theorem trivial_width (H : Type) [AddCommGroup H] [Subsingleton H] (a : ℕ) :
    width p H a = 0 := by
  exact finrank_zero_of_subsingleton

theorem kill_lower [∀ i, NeZero (m i)] (hp : ∀ i, p ∣ m i)
    (H : Type) [AddCommGroup H] [Subsingleton H] :
    Fintype.card I ≤ dist (∀ i, ZMod (m i)) H := by
  let G := ∀ i, ZMod (m i)
  let s := Set.range (fun i => gap (atIndex G i) (atIndex H i))
  have hs : BddAbove s := by
    have hf := ((genuine G).2.union (genuine H).2).image
      (fun i => gap (atIndex G i) (atIndex H i))
    apply (hf.insert 0).bddAbove.mono
    rintro _ ⟨i,rfl⟩
    by_cases he : atIndex G i = 0 ∧ atIndex H i = 0
    · exact Or.inl (by simp [gap,he.1,he.2])
    have hh : atIndex G i ≠ 0 ∨ atIndex H i ≠ 0 := by tauto
    exact Or.inr ⟨i,hh,rfl⟩
  let l : Index := (⟨p,(Fact.out : p.Prime)⟩,0)
  have hh := le_csSup hs (Set.mem_range_self l)
  change gap (width p G 0) (width p H 0) ≤ dist G H at hh
  rw [trivial_width p H] at hh
  have := first_layer m p hp
  exact this.trans (by simpa [gap] using hh)
end
end Layers
#print axioms Layers.kill_lower
