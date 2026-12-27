import ColumnKernel
open HomotopyTypes Layers Finset Module Triangular
open scoped Classical
namespace SingleSlot
namespace Degrees
noncomputable section
variable {I X : Type} {d n k l : ℕ} {Y Z : Faces n} {e : Options n k I}

theorem other_degrees {A : Type} [AddCommGroup A] (hy : RealizesTree d Y A)
    (hf : ∀ F : Finset (Fin n), F.card ≤ d → F ∈ Z) (hb : ∀ F ∈ Z, F.card ≤ d+1)
    (j : ℕ) (hj : j ≠ d) (hj' : j ≠ d+1) : Subsingleton (Homology Z j) := by
  obtain ⟨_,_,hs,ht,_,_,_,_,ho⟩ := hy
  have same (r : ℕ) (hr : r ≠ d+1) : chains Z r = chains Y r := by
    apply same_chains
    intro F h
    by_cases h' : r ≤ d
    · exact iff_of_true (hf F (by omega)) (hs F (by omega))
    exact iff_of_false (fun hF => by have := hb F hF;omega)
      (fun hF => by have := ht F hF;omega)
  have hi := ho j hj
  unfold Homology cycles
  rw [same j hj',same (j+1) (by omega)]
  exact hi

open SingleSlot.Quantitative
variable [Fintype I] [Nontrivial I]
variable (T : Type) [AddCommGroup T] [Finite T] (G : I → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]

theorem all_subsets (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hb : budget G k ≤ Registers.constant (Fintype.card I) * (n-2).choose d)
    (hk : 0 < k) (h : compatible T G k) :
    ∃ (Y : Faces n) (e : Options n k I), Joint d T G Y e ∧
    (⋂ i, diagonalTree Y e i) = Y ∧
    ∃ (l : ℕ) (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ),
      (∀ i j, Interlaced (a i j) (b j)) ∧
      (∀ j t, 0 < b j t) ∧ (∀ i j t, 0 < a i j t) ∧
      Nonempty (T ≃+ (∀ j t, ZMod (b j t))) ∧
      (∀ i, Nonempty (G i ≃+ (∀ j t, ZMod (a i j t)))) ∧
      ∀ S : Set (Fin k × I), let Z := Y ∪ e '' S
        IsComplex Z ∧ (tops d Z).card + k = (n-1).choose d + S.ncard ∧
        Nonempty (Homology Z d ≃+ (Lattice k l ⧸ (selected b a S).range)) ∧
        Nonempty (Homology Z (d+1) ≃+ (selected b a S).ker) ∧
        ∀ j, j ≠ d → j ≠ d+1 → Subsingleton (Homology Z j) := by
  obtain ⟨Y,e,H,l,b,a,hi,hb',ha,ht,hg,hc⟩ := fixed_entire T G hd hn hb hk h
  refine ⟨Y,e,H,H.intersection,l,b,a,hi,hb',ha,ht,hg,?_⟩
  intro S Z
  let i := Classical.arbitrary I
  have tr := H.targets i
  have bound : ∀ F ∈ Z, F.card ≤ d+1 := by
    rintro F (hF|⟨p,_,rfl⟩)
    · exact tr.2.2.2.1 _ (Or.inl hF)
    exact (H.outside p).2.le
  have sk (F : Finset (Fin n)) (hF : F.card ≤ d) : F ∈ Z := Or.inl (H.skel F hF)
  have cnt := H.all_counts S
  refine ⟨?_,cnt,?_,kernel_iso tr (fun F hF => sk F hF.le) bound b a S cnt (hc S).some,
    other_degrees tr sk bound⟩
  · intro F hF F' h'
    by_cases he : F' = F
    · exact he.symm ▸ hF
    have := card_lt_card (show F' ⊂ F from ⟨h',fun h'' => he (Subset.antisymm h' h'')⟩)
    have := bound F hF
    exact sk F' (by omega)
  rw [selected_range]
  exact hc S

end
end Degrees
end SingleSlot
#print axioms SingleSlot.Degrees.all_subsets
