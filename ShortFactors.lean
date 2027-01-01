module
public import BinaryBudget
@[expose] public section

open Finset HomotopyTypes HomotopyTypes.Blocks Layers Triangular
namespace SingleSlot.Quantitative
noncomputable section
variable {I : Type} {d n k l : ℕ}

theorem size_floor (A : Type) [AddCommGroup A] [Finite A] :
    (Nat.log 2 (Nat.card A) : ℝ) ≤ logSize A := by
  rw [logSize,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast
    (Nat.pow_log_le_self 2 (Nat.card_pos (α:=A)).ne'))

theorem compact_factors (A : Type) [AddCommGroup A] [Finite A]
    (hm : Nat.log 2 (Nat.card A) ≤ l) :
    ∃ m : Fin l → ℕ, Chain m ∧ Nonempty (A ≃+ (∀ i, ZMod (m i))) := by
  obtain ⟨N,hN⟩ := invariant_factors A
  obtain ⟨a,ha,⟨e⟩⟩ := hN (l+N) (by omega)
  let f : Fin l → Fin (l+N) := Fin.castAdd N
  have hi : Function.Injective f := Fin.castAdd_injective _ _
  have he (j : Fin (l+N)) (hj : ¬∃ i, f i = j) : a j = 1 := by
    have hjl : l ≤ j.val := by
      by_contra! h
      exact hj ⟨⟨j.val,h⟩,Fin.ext rfl⟩
    by_contra h
    have h₁ : 2 ≤ a j := by have := ha.1 j; omega
    have hc : Nat.card A = ∏ i, a i := by
      rw [Nat.card_congr e.toEquiv,Nat.card_pi]
      simp [Nat.card_zmod]
    let S := univ.filter (fun i : Fin (l+N) => i ≤ j)
    have hs : S.card = j.val+1 := by
      have : S = Finset.Iic j := by ext; simp [S]
      rw [this,Fin.card_Iic]
    have hh : 2^(j.val+1) ≤ Nat.card A := by
      rw [hc,← hs,← prod_const]
      refine (prod_le_prod (s:=S) (f:=fun _ => 2) (g:=a) ?_).trans
        (prod_le_prod_of_subset_of_one_le (subset_univ _) (fun i _ _ => ha.1 i))
      intro i h'
      exact h₁.trans (Nat.le_of_dvd (ha.1 i) (ha.2 i j (mem_filter.mp h').2))
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hh
    omega
  let g : (∀ i, ZMod (a i)) →+ (∀ i, ZMod (a (f i))) :=
    {toFun := fun x i => x (f i),map_add' := fun _ _ => rfl,map_zero' := rfl}
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      funext j
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i,rfl⟩ := hj
        exact congrFun h i
      exact (ZMod.subsingleton_iff.mpr (he _ hj)).elim _ _
    intro y
    let ext := fun j i (h : f i = j) => (h ▸ y i : ZMod (a j))
    refine ⟨fun j => if h : ∃ i, f i = j then ext j h.choose h.choose_spec else 0,?_⟩
    funext i
    have hx : ∃ k, f k = f i := ⟨i,rfl⟩
    change (if h : ∃ k, f k = f i then ext _ h.choose h.choose_spec else 0) = _
    rw [dite_eq_left hx]
    have : ∀ u (hu : f u = f i), ext (f i) u hu = y i := by
      intro u hu; obtain rfl := hi hu; rfl
    exact this _ _
  exact ⟨a ∘ f,⟨fun i => ha.1 _,fun i j h => ha.2 _ _ h⟩,
    ⟨e.trans (AddEquiv.ofBijective g hg)⟩⟩

theorem card_mono (T : Type) [AddCommGroup T] [Finite T] (G : I → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)] (h : compatible T G k) (i : I) :
    Nat.card T ≤ Nat.card (G i) := by
  let a := Nat.log 2 (Nat.card T)
  let b := Nat.log 2 (Nat.card (G i))
  obtain ⟨t,ht,⟨e⟩⟩ := compact_factors T (show a ≤ a+b by omega)
  obtain ⟨g,hg,⟨f⟩⟩ := compact_factors (G i) (show b ≤ a+b by omega)
  rw [Nat.card_congr e.toEquiv,Nat.card_congr f.toEquiv,Nat.card_pi,Nat.card_pi]
  simp only [Nat.card_zmod]
  exact prod_le_prod fun j _ => Nat.le_of_dvd (hg.1 _) (SingleSlot.compare ht hg e f (k:=0)
    (fun p u => (h i p u).1) j j le_rfl)

end
end SingleSlot.Quantitative
#print axioms SingleSlot.Quantitative.compact_factors
#print axioms SingleSlot.Quantitative.card_mono
