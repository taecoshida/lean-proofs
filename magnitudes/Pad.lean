import Magnitude

/-! Zero extension preserves primitive circuits and their exact magnitudes. -/
namespace HexMin
set_option maxHeartbeats 900000

theorem padPair {n q r s : Nat} (hn : 0 < n) (hq : n ≤ q) {f : Arr 3 n} (hf : ExactPair f r s) :
    ExactPair (cut q (extend f)) r s := by
  obtain ⟨⟨hk,⟨w,hw⟩,hc⟩,hp,⟨⟨u,hu,hU⟩,hmax⟩,⟨⟨v,hv,hV⟩,hmin⟩,habs⟩ := hf
  let inc : Pt 3 n → Pt 3 q := fun x k => ⟨x k,Nat.lt_of_lt_of_le (x k).isLt hq⟩
  let F := cut q (extend f)
  have ein : ∀ x, F (inc x) = f x := extend_eq f
  have b : ∀ x y z, extend f x y z ≠ 0 → x < n ∧ y < n ∧ z < n := by
    intro x y z he; apply Classical.byContradiction; intro h; apply he
    unfold extend; rw [dite_eq_right h]
  have lift : ∀ y, F y ≠ 0 → ∃ x, inc x = y := by
    intro y he
    obtain ⟨h1,h2,h3⟩ := b _ _ _ he
    refine ⟨mk3 _ _ _ h1 h2 h3,?_⟩
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  change ExactPair F _ _
  refine ⟨⟨cut_ker hq b (extend_ker hk hn),⟨inc w,by rwa [ein]⟩,?_⟩,
    fun d hd => hp d (fun x => by rw [← ein]; exact hd _),
    ⟨⟨inc u,by rwa [ein],by rwa [ein]⟩,?_⟩,
    ⟨⟨inc v,by rwa [ein],by rwa [ein]⟩,?_⟩,?_⟩
  · intro g hg nz sub y hy
    let h : Arr 3 n := fun x => g (inc x)
    have bk : ∀ x y z, extend g x y z ≠ 0 → x < n ∧ y < n ∧ z < n := by
      intro x y z he
      unfold extend at he; split at he
      · exact b _ _ _ (sub _ he)
      · exact absurd rfl he
    have hh : InKer h := by
      have hk' := extend_ker hg (Nat.lt_of_lt_of_le hn hq)
      have ee : h = cut n (extend g) := by
        funext x; exact (extend_eq g (inc x)).symm
      rw [ee]
      apply cut_ker (Nat.le_refl n) bk
      constructor
      · intro y z; rw [← hk'.X y z]; exact (sumN_ext hq fun x hx => by
          apply Classical.byContradiction; intro he; have := bk x y z he; omega).symm
      · intro x z; rw [← hk'.Y x z]; exact (sumN_ext hq fun y hy => by
          apply Classical.byContradiction; intro he; have := bk x y z he; omega).symm
      · intro x y; rw [← hk'.Z x y]; exact (sumN_ext hq fun z hz => by
          apply Classical.byContradiction; intro he; have := bk x y z he; omega).symm
    obtain ⟨p,hp⟩ := nz
    obtain ⟨x,rfl⟩ := lift p (sub p hp)
    obtain ⟨z,rfl⟩ := lift y hy
    exact hc h hh ⟨x,hp⟩ (fun w he => by rw [← ein]; exact sub _ he) z (by rwa [← ein])
  · intro y
    by_cases h : F y = 0
    · simp [h]
    obtain ⟨x,rfl⟩ := lift y h; rw [ein]; exact hmax x
  · intro y h; obtain ⟨x,rfl⟩ := lift y h
    rw [ein] at h ⊢; exact hmin x h
  · intro y h; obtain ⟨x,rfl⟩ := lift y h
    rw [ein] at h ⊢; exact habs x h

end HexMin
#print axioms HexMin.padPair
