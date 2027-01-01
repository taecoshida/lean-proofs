module
public import Eventual
@[expose] public section

/-! Taking the componentwise gcd of the padded invariant factors
gives a group whose profile is the componentwise minimum. -/
open Finset Layers HomotopyTypes
namespace SingleSlot
noncomputable section
variable {I A H : Type} {l k : ℕ}
  [AddCommGroup A] [AddCommGroup H] [Finite A] [Finite H]

theorem gap_at (p : Nat.Primes) (t : ℕ) :
    profile A p t ≤ profile H p t + dist A H ∧
    profile H p t ≤ profile A p t + dist A H := by
  let f (i : Index) := gap (atIndex A i) (atIndex H i)
  let S := {i : Index | atIndex A i ≠ 0} ∪ {i : Index | atIndex H i ≠ 0}
  have hs : S.Finite := (genuine A).2.union (genuine H).2
  have hb : BddAbove (Set.range f) := by
    apply Set.Finite.bddAbove
    refine ((hs.image f).insert 0).subset ?_
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ S
    · exact Or.inr ⟨i,hi,rfl⟩
    have ha : atIndex A i = 0 := by by_contra hn; exact hi (Or.inl hn)
    have hh : atIndex H i = 0 := by by_contra hn; exact hi (Or.inr hn)
    exact Or.inl (by simp [f,gap,ha,hh])
  have he : gap (profile A p t) (profile H p t) ≤ dist A H :=
    le_csSup hb (Set.mem_range_self (f:=f) (p,t))
  unfold gap at he
  omega

omit [Finite A] in
theorem width_bound {m : Fin l → ℕ} (h : Chain m) (e : A ≃+ (∀ i, ZMod (m i)))
    (p : Nat.Primes) (t : ℕ) : profile A p t ≤ l := by
  have : Fact p.val.Prime := ⟨p.property⟩
  change width p.val A t ≤ l
  rw [width_equiv _ e,count _ _ m h.1,← card_filter]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

variable [Fintype I] [Nonempty I] (G : I → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]

theorem meet_group (h : ∀ i j (p : Nat.Primes) t, profile (G i) p t ≤ profile (G j) p t + k) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T), compatible T G k := by
  choose n hn using fun i => invariant_factors (G i)
  let r := univ.sup n
  choose a ha hf using fun i => hn i r (le_sup (f:=n) (mem_univ i))
  let u := fun i => (hf i).some
  let b := fun (j : Fin r) => univ.gcd (fun i => a i j)
  let i₀ := Classical.arbitrary I
  have hb : Chain b := by
    constructor
    · intro j
      exact Nat.pos_of_ne_zero (gcd_ne_zero_iff.mpr ⟨i₀,mem_univ _,((ha i₀).1 j).ne'⟩)
    · intro s t he
      exact dvd_gcd fun i hi => (gcd_dvd (f:=fun i => a i t) hi).trans ((ha i).2 _ _ he)
  have : ∀ j, NeZero (b j) := fun j => ⟨(hb.1 j).ne'⟩
  let T := ∀ j, ZMod (b j)
  let e := AddEquiv.refl T
  refine ⟨T,inferInstance,inferInstance,fun i p t => ?_⟩
  have eq (j : Fin r) : j.val < profile T p t ↔ ∀ i, j.val < profile (G i) p t := by
    rw [← indexed hb e p t j]
    simp only [b,Finset.dvd_gcd_iff,mem_univ,true_implies]
    exact forall_congr' (fun i => indexed (ha i) (u i) p t j)
  constructor
  · by_contra! he
    let j : Fin r := ⟨profile (G i) p t,he.trans_le (width_bound hb e p t)⟩
    exact lt_irrefl _ ((eq j).mp he i)
  · by_contra! he
    have hh : profile T p t < r := by have := width_bound (ha i) (u i) p t; omega
    let j : Fin r := ⟨profile T p t,hh⟩
    apply lt_irrefl (profile T p t)
    apply (eq j).mpr
    intro q
    change profile T p t < _
    have := h i q p t
    omega
end
end SingleSlot
#print axioms SingleSlot.gap_at
#print axioms SingleSlot.meet_group
