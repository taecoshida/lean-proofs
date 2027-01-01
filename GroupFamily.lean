module
public import FromProfile
@[expose] public section

/-! Arbitrary finite abelian targets, common permanent presentation,
and all transversals. These are integral matrices before simplicial realization. -/
namespace SingleSlot
noncomputable section
variable {I : Type} [Fintype I] (T : Type) [AddCommGroup T] [Finite T]
  (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]

theorem family_presentation {k : ℕ} (hk : 0 < k) (h : compatible T G k) :
    ∃ (l : ℕ) (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ),
      (∀ i j, Interlaced (a i j) (b j)) ∧
      Function.Injective (common (r:=fun _ => l) b) ∧
      Nonempty (((Fin k → K l → ℤ) ⧸ (common (r:=fun _ => l) b).range) ≃+ (Fin k → ℤ) × T) ∧
      (∀ i, Nonempty (((Fin k → K l → ℤ) ⧸ (chosen (r:=fun _ => l) b a (fun _ => i)).range) ≃+ G i)) ∧
      ∀ s : Fin k → I, Function.Injective (chosen (r:=fun _ => l) b a s) ∧
        Finite ((Fin k → K l → ℤ) ⧸ (chosen (r:=fun _ => l) b a s).range) := by
  obtain ⟨l,b,a,hb,ha,hi,⟨e⟩,f⟩ := arrays T G hk h
  obtain ⟨u,⟨v⟩⟩ := unfilled (r:=fun _ => l) b hb
  have hs := transversal (r:=fun _ => l) b a hi ha
  refine ⟨l,b,a,hi,u,⟨v.trans ((AddEquiv.refl _).prodCongr e.symm)⟩,?_,?_⟩
  · intro i
    exact ⟨(hs (fun _ => i)).2.some.trans (f i).some.symm⟩
  · intro s
    have : ∀ j t, NeZero (a (s j) j t) := fun j t => ⟨(ha _ _ _).ne'⟩
    obtain ⟨u',⟨v'⟩⟩ := hs s
    exact ⟨u',Finite.of_injective v' v'.injective⟩
end
end SingleSlot
#print axioms SingleSlot.family_presentation
