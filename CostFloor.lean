module
public import FixedFamily
@[expose] public section

open HomotopyTypes HomotopyTypes.Blocks Layers VertexCost Real Filter Topology
namespace SingleSlot.Quantitative
noncomputable section


variable {I : Type} [Fintype I] (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]
    {d : ℕ}

theorem profile_size (A : Type) [AddCommGroup A] [Finite A] (u : Layers.Index) :
    (atIndex A u : ℝ) ≤ logSize A := by
  let p := u.1.val
  have hp : p.Prime := u.1.property
  have : Fact p.Prime := ⟨hp⟩
  let D := level A p u.2
  let V := ModN D p
  let e := (Module.finBasis (ZMod p) V).equivFun.toEquiv
  have hh : Nat.card V = p ^ (atIndex A u) := by
    rw [Nat.card_congr e,Nat.card_fun,Nat.card_zmod,Nat.card_fin]
    rfl
  have h : 2 ^ (atIndex A u) ≤ Nat.card A := by
    refine (Nat.pow_le_pow_left hp.two_le _).trans ?_
    rw [← hh]
    exact (Nat.card_le_card_of_surjective _ (Submodule.Quotient.mk_surjective _)).trans
      (Nat.card_le_card_of_injective _ D.subtype_injective)
  rw [logSize,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

theorem diameter_size (j : I) (h : ∀ i, logSize (G i) ≤ logSize (G j)) :
    (diameter G : ℝ) ≤ logSize (G j) := by
  have : Nonempty I := ⟨j⟩
  obtain ⟨⟨a,b⟩,_,he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (I × I))
    Finset.univ_nonempty (fun p => Layers.dist (G p.1) (G p.2))
  obtain ⟨u,hu⟩ := attained (G:=G a) (H:=G b)
  have eq : diameter G = Layers.dist (G a) (G b) := he
  rw [eq,← hu]
  have hp := (profile_size (G a) u).trans (h a)
  have hq := (profile_size (G b) u).trans (h b)
  rw [gap,Nat.cast_max]
  exact max_le ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hp)
    ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hq)

variable [Nontrivial I] (j : I) [Nontrivial (G j)]

theorem lower (hd : 2 ≤ d) :
    (loss d)⁻¹ ≤ (minimum G d:ℝ)/(alpha d (G j)*d) := by
  obtain ⟨C,hC⟩ := overhead G
  have hb := (vertex_floor G j (hC d hd).2.1).2
  have ha := alpha_ge (G j) d
  exact (two_sided (G j) hd false).1.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity))

theorem fixed_lower (hd : 2 ≤ d) :
    ((d:ℝ) / (loss d * exp 1)) * x d (G j) ≤ minimum G d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : 0 < loss d := by unfold VertexCost.loss; positivity
  have ha := alpha_ge (G j) d
  have h := (phi_bounds ha).2
  rw [alpha_spec] at h
  have hl := lower G j hd
  rw [le_div_iff₀ (by positivity),inv_mul_le_iff₀ hs] at hl
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left h hd'.le) (by
    linarith only [mul_le_mul_of_nonneg_right hl (Real.exp_pos 1).le])

#print axioms profile_size
#print axioms diameter_size
#print axioms lower
#print axioms fixed_lower
end
end SingleSlot.Quantitative
