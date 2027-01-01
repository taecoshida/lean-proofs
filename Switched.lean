module
public import TopCount
public import Propagation
@[expose] public section

/-! The universal solution after the switches, and the homology in every rank. -/
open Finset
namespace HomotopyTypes.Blocks.Setup
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {s k N : ℕ} {A : Type} [LinearOrder A]
  {ι : Type} {D : Setup V s k N A ι}

variable {J : Set ι}
def poly (D : Setup V s k N A ι) (J : Set ι) := complexOf (k+2) (D.switched J) D.relations

omit [Fintype V] in
theorem order_pos (D : Setup V s k N A ι) (J : Set ι) (i : ι) : 0 < D.orderAt J i := by
  unfold orderAt
  split
  · exact Nat.zero_lt_one
  · exact D.m_pos i

omit [Fintype V] in
theorem s_spec {q : Finset V} (h : q ∈ D.switched J) : ⊥ ∉ q ∧ q.card = k+2 :=
  wide_spec (D.support_wide _ h)

omit [Fintype V] in
theorem rational_solutions (D : Setup V s k N A ι) (J : Set ι) :
    ∀ (H : Type) [AddCommGroup H] [Module ℚ H] (g : Finset V → H),
    Satisfies (D.switched J) D.relations g → ∀ q, ⊥ ∉ q → q.card = k+2 → g q = 0 := by
  intro H _ _ g hg q h1 h2
  by_cases hq : q ∈ D.wide
  · obtain ⟨i, t, x, y, h, rfl⟩ := hq
    obtain ⟨ζ, z1, z2⟩ := solve_switched hg i
    have hm : (D.orderAt J i : ℚ) ≠ 0 := by exact_mod_cast (D.order_pos J i).ne'
    have : ζ = 0 := by
      have : (D.orderAt J i : ℚ) • ζ = 0 := by rw [← z1]; exact Nat.cast_smul_eq_nsmul ℚ _ _
      exact (smul_eq_zero.mp this).resolve_left hm
    have z3 := z2 t x y h
    rw [this, smul_zero] at z3
    unfold Frame.pair at z3
    split_ifs at z3
    · exact z3
    · exact neg_eq_zero.mp z3
  · exact hg.1 q (fun h => hq (D.support_wide _ h))

theorem square [Finite ι] (D : Setup V s k N A ι) (J : Set ι) :
    D.relations.ncard = (D.switched J).ncard :=
  le_antisymm (by rw [D.switched_size]; exact relation_count)
    (full_rank_lower relations_spec (fun _ => s_spec) (D.rational_solutions J))

theorem poly_top [Finite ι] (D : Setup V s k N A ι) (J : Set ι) :
    Subsingleton (Homology (D.poly J) (k+3)) :=
  homology_top relations_spec (fun _ => s_spec) (D.square J).le (D.rational_solutions J)

theorem poly_count [Finite ι] (D : Setup V s k N A ι) (J : Set ι) :
    (topFaces (k+2) (D.poly J)).ncard = (Fintype.card V - 1).choose (k+2) :=
  count_topFaces relations_spec (fun _ => s_spec) (D.square J)

section
variable [Inhabited ι] [DecidableEq ι]
omit [Fintype V] in
theorem character_switched (D : Setup V s k N A ι) (J : Set ι) :
    Satisfies (D.switched J) D.relations (D.character J) := by
  classical
  refine ⟨fun q hq => ?_,(D.character_satisfies J).2⟩
  by_cases h : q ∈ D.wide
  · rcases wide_split h with hr|⟨i,rfl⟩
    · have hh : q ∈ D.entry '' J := by
        by_contra he; exact hq (Or.inl ⟨hr, he⟩)
      obtain ⟨i,hi,rfl⟩ := hh
      unfold character entry port
      rw [coordinate_live (extend_live (D.entry_live i))]
      have z : Subsingleton (ZMod (D.orderAt J i)) := by simp [orderAt,hi]; infer_instance
      exact (congrArg (Pi.single (M := fun j => ZMod (D.orderAt J j)) i)
        (Subsingleton.elim _ (0 : ZMod (D.orderAt J i)))).trans (Pi.single_zero _)
    · have hi : i ∉ J := fun h => hq (Or.inr ⟨i,h,rfl⟩)
      have hp := D.ℓ_pos i
      have he := (c_ne_d (D.output_live i).1).symm
      have e : 2 * D.X i (D.ℓ i - 1) - D.θ i (D.ℓ i - 1) = (D.m i : ℤ) := by
        unfold θ
        rw [Nat.sub_add_cancel hp,D.X_last]; ring
      have hb : Aux.b < .col (D.d i (D.ℓ i - 1)) := ab_lt (Or.inr rfl) _
      unfold character output port
      rw [coordinate_live (D.output_live i)]
      have hz : (D.m i : ZMod (D.orderAt J i)) = 0 := by unfold orderAt; rw [ite_eq_right hi]; exact ZMod.natCast_self _
      simp [hb,coef,half,he,e,hz]
  · exact D.character_dead J q h

theorem poly_iso [Fintype ι] (D : Setup V s k N A ι) (J : Set ι) :
    Nonempty (Homology (D.poly J) (k + 2) ≃+ ∀ i, ZMod (D.orderAt J i)) := by
  refine homology_iso relations_spec (D.orderAt J) (fun _ => s_spec)
    (fun q => (D.coordinate q).2) (fun q => (D.coordinate q).1) (D.character_switched J) ?_ ?_
  · intro H _ g hg
    choose ζ z1 z2 using fun i => solve_switched hg i
    refine ⟨ζ, z1, fun q _ _ => ?_⟩
    by_cases hq : q ∈ D.wide
    · obtain ⟨i, t, x, y, h, rfl⟩ := hq
      have := z2 i t x y h
      rw [coordinate_live h]
      unfold Frame.pair at this
      simp only [b_lt] at this
      split_ifs at this ⊢
      · rw [one_mul]; exact this
      · rw [neg_one_mul, neg_smul, ← this, neg_neg]
    · rw [hg.1 q (fun h => hq (D.support_wide _ h)), coordinate_dead hq, zero_smul]

  · intro i
    have h : D.LiveAt i 0 .a (.col (D.d i 0)) := ⟨D.ℓ_pos i,by simp [Live]⟩
    refine ⟨_,Or.inl ⟨⟨i,0,_,_,h,rfl⟩,?_⟩,?_,?_⟩
    · rintro ⟨j,_,e⟩
      obtain ⟨rfl,_,_,eq⟩ := decode (D.entry_live j) h e
      exact (c_ne_d h.1) (Aux.col.inj eq)
    · rw [coordinate_live (extend_live h)]
    · rw [coordinate_live (extend_live h)]
      have hb : Aux.a < .col (D.d i 0) := ab_lt (Or.inl rfl) _
      simp [hb, coef, half, signAt]
end

theorem empty_poly [IsEmpty ι] (D : Setup V s k N A ι) (J : Set ι) :
    Subsingleton (Homology (D.poly J) (k+2)) := by
  have hR : ∀ q, q ∉ D.switched J := by
    intro q h
    obtain ⟨i,_⟩ := D.support_wide _ h
    exact isEmptyElim i
  refine ⟨fun x y => ?_⟩
  have key : ∀ x : Homology (D.poly J) (k+2), x = 0 := by
    intro x
    obtain ⟨⟨f, hf, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change f ∈ _
    rw [cycle_eq hb]
    refine Submodule.sum_mem _ fun q hq => ?_
    by_cases h0 : f q = 0
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ?_)
    intro G hG
    have : G = insert ⊥ q := by
      by_contra hne; exact hG (by simp [cell, hne])
    subst this
    have hc := (hf q h0).2
    have : (insert ⊥ q).card = k + 2 + 1 := by rw [card_insert_of_notMem (mem_filter.mp hq).2, hc]
    exact ⟨Or.inr (Or.inl ⟨q,(mem_filter.mp hq).2,hc,hR q,rfl⟩), this⟩
  rw [key x, key y]

end HomotopyTypes.Blocks.Setup
