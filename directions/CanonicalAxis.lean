import IntegralDirections
/-! Every rational direction contains exactly one primitive vector with
    positive first nonzero entry. -/
namespace KSProbe.Axes
open Projectivization

def PositiveFirst (x : IV) : Prop :=
  ∃ i, 0 < x i ∧ ∀ j < i, x j = 0

theorem sign_choice {x : IV} (h : rational x ≠ 0) :
    PositiveFirst x ∨ PositiveFirst (-x) := by
  have hex : ∃ i, x i ≠ 0 := by
    by_contra! hz
    exact h (by ext i; simp [rational,hz i])
  obtain ⟨i,hn,hs⟩ := Set.exists_min_image {i : Fin 3 | x i ≠ 0} id
    (Set.toFinite _) hex
  have he (j : Fin 3) (hj : j < i) : x j = 0 := by
    by_contra e
    exact hj.not_ge (hs j e)
  rcases lt_or_gt_of_ne (show x i ≠ 0 from hn) with hi|hi
  · exact Or.inr ⟨i,by simpa,fun j hj => by simp [he j hj]⟩
  · exact Or.inl ⟨i,hi,he⟩

theorem not_both {x : IV} (h : PositiveFirst x) : ¬ PositiveFirst (-x) := by
  obtain ⟨i,hi,hb⟩ := h
  rintro ⟨j,hj,ha⟩
  simp only [Pi.neg_apply,neg_eq_zero,neg_pos] at hj ha
  rcases lt_trichotomy i j with he|rfl|he
  · exact hi.ne' (ha _ he)
  · exact hi.not_ge hj.le
  · exact hj.ne (hb _ he)

def Represents (p : Dir) (x : IV) : Prop :=
  Primitive x ∧ PositiveFirst x ∧ ∃ hn : rational x ≠ 0, mk ℚ (rational x) hn = p

theorem exists_axis (p : Dir) : ∃ x, Represents p x := by
  obtain ⟨v,hp,hv,a,_,ha⟩ := integral_axis p.rep_ne_zero
  rcases sign_choice hv with h|h
  · refine ⟨v,hp,h,hv,?_⟩
    conv_rhs => rw [← p.mk_rep]
    exact ((mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨a,ha.symm⟩).symm
  have hh : rational (-v) = -rational v := by ext i; simp [rational]
  refine ⟨-v,fun d hd => hp d (fun i => dvd_neg.mp (hd i)),h,by rw [hh]; exact neg_ne_zero.mpr hv,?_⟩
  conv_rhs => rw [← p.mk_rep]
  exact ((mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨-a,by rw [hh,neg_smul,smul_neg,neg_neg,← ha]⟩).symm

theorem unique_axis (p : Dir) : ∃! x, Represents p x := by
  obtain ⟨x,hx⟩ := exists_axis p
  refine ⟨x,hx,?_⟩
  rintro y ⟨hpy,hy,hn',he'⟩
  obtain ⟨hpx,hx,hn,he⟩ := hx
  have eq := he'.trans he.symm
  have heq : x ⬝ᵥ x = y ⬝ᵥ y := by
    have h := Nat.dvd_antisymm
      (Int.natAbs_dvd_natAbs.mpr (norm_divides hn hn' hpx eq.symm))
      (Int.natAbs_dvd_natAbs.mpr (norm_divides hn' hn hpy eq))
    simpa only [Int.natAbs_of_nonneg (norm_nonneg x),Int.natAbs_of_nonneg (norm_nonneg y)] using
      congrArg (Nat.cast : ℕ → ℤ) h
  obtain ⟨t,ht⟩ := (mk_eq_mk_iff' _ _ _ _ _).mp eq
  have ht' : t^2 = 1 := by
    apply mul_right_cancel₀ (dot_self_ne_zero hn)
    rw [one_mul]
    calc
      _ = rational y ⬝ᵥ rational y := by
        rw [← ht,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
        ring
      _ = _ := by rw [rational_dot,rational_dot,heq]
  rcases sq_eq_one_iff.mp ht' with e|e
  · rw [e,one_smul] at ht
    funext i
    exact_mod_cast (show (y i : ℚ) = x i from congrFun ht.symm i)
  · rw [e,neg_smul,one_smul] at ht
    have hn' : y = -x := by
      funext i
      change y i = -x i
      exact_mod_cast (show (y i : ℚ) = - (x i : ℚ) from congrFun ht.symm i)
    exact False.elim (not_both hx (hn' ▸ hy))

end KSProbe.Axes
#print axioms KSProbe.Axes.unique_axis
