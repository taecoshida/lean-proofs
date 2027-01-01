module
public import FiniteSupport
public import Necessity
@[expose] public section

/-! The distance uses all primes and all positive layers, with the
second coordinate zero-based. It is a maximum on finite groups. -/
open HomotopyTypes
namespace Layers
noncomputable section

abbrev Index := Nat.Primes × ℕ
def atIndex (G : Type) [AddCommGroup G] (i : Index) := profile G i.1 i.2
def gap (x y : ℕ) := max (x-y) (y-x)
def dist (G H : Type) [AddCommGroup G] [AddCommGroup H] :=
  sSup (Set.range fun i => gap (atIndex G i) (atIndex H i))

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
theorem dist_le {k : ℕ} (h : ∀ i, atIndex G i ≤ atIndex H i + k ∧
    atIndex H i ≤ atIndex G i + k) : dist G H ≤ k := by
  apply csSup_le'
  rintro _ ⟨i,rfl⟩
  have := h i
  dsimp only [gap]; omega

theorem attained [Finite G] [Finite H] :
    ∃ i, gap (atIndex G i) (atIndex H i) = dist G H := by
  let S := {i | atIndex G i ≠ 0} ∪ {i | atIndex H i ≠ 0}
  have hf : S.Finite := (genuine G).2.union (genuine H).2
  let f : Index → ℕ := fun i => gap (atIndex G i) (atIndex H i)
  have hh : (Set.range f).Finite := by
    refine ((hf.image f).insert 0).subset ?_
    rintro _ ⟨i,rfl⟩
    by_cases h : i ∈ S
    · exact Or.inr ⟨i,h,rfl⟩
    have he : atIndex G i = 0 := by by_contra hn; exact h (Or.inl hn)
    have he' : atIndex H i = 0 := by by_contra hn; exact h (Or.inr hn)
    exact Or.inl (by simp [f,he,he',gap])
  let i : Index := (⟨2,Nat.prime_two⟩,0)
  exact Nat.sSup_mem (s:=Set.range f) ⟨_,i,rfl⟩ hh.bddAbove

theorem dist_equiv {G' H' : Type} [AddCommGroup G'] [AddCommGroup H']
    (g : G ≃+ G') (h : H ≃+ H') : dist G H = dist G' H' := by
  have he (i : Index) : gap (atIndex G i) (atIndex H i) = gap (atIndex G' i) (atIndex H' i) := by
    have : Fact i.1.val.Prime := ⟨i.1.property⟩
    exact congrArg₂ gap (width_equiv i.1.val g i.2) (width_equiv i.1.val h i.2)
  unfold dist; simp_rw [he]

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ} {X Y : Set (Finset V)}
theorem lower (hx : full d X) (hy : full d Y)
    (hc : (tops d X).card = (tops d Y).card) :
    dist (Homology X d) (Homology Y d) ≤ (extra d X Y).card := by
  apply dist_le
  intro i
  have : Fact i.1.val.Prime := ⟨i.1.property⟩
  have he : (extra d X Y).card = (extra d Y X).card := by
    unfold extra
    rw [Finset.card_sdiff_comm hc]
  exact ⟨face_difference hx hy i.1.val i.2,he.symm ▸ face_difference hy hx i.1.val i.2⟩

theorem diameter_lower {I : Type} {k : ℕ} (Z : I → Set (Finset V)) (hi : ∀ i, full d (Z i))
    (hc : ∀ i, (tops d (⋂ j, Z j)).card + k = (tops d (Z i)).card)
    (i j : I) : dist (Homology (Z i) d) (Homology (Z j) d) ≤ k := by
  apply dist_le
  intro l
  have : Fact l.1.val.Prime := ⟨l.1.property⟩
  exact ⟨common_bound Z hi hc i j _ l.2,common_bound Z hi hc j i _ l.2⟩
end
end Layers
#print axioms Layers.attained
#print axioms Layers.lower
#print axioms Layers.diameter_lower
