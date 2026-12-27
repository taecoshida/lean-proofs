import SixNorm
/-! The full direction–involution dictionary over the rational numbers. -/
open Matrix
namespace KSProbe.Axes
noncomputable section

def turns (p : Dir) := rot p.rep p.rep_ne_zero
theorem invol (p : Dir) : IsInvol (turns p) := rot_isInvol _
theorem mk_turns {x : V} (hx : x ≠ 0) :
    turns (Projectivization.mk ℚ x hx) = rot x hx := by
  obtain ⟨t,ht⟩ := Projectivization.exists_smul_eq_mk_rep ℚ x hx
  apply Subtype.ext
  change rotM (Projectivization.mk ℚ x hx).rep = rotM x
  rw [← ht]
  exact rotM_smul x t.ne_zero

theorem action (x y : V) :
    rotM x *ᵥ y = (2 / (x ⬝ᵥ x) * (x ⬝ᵥ y)) • x - y := by
  rw [rotM,sub_mulVec,smul_mulVec,vecMulVec_mulVec,one_mulVec]
  rw [show MulOpposite.op (x ⬝ᵥ y) • x = (x ⬝ᵥ y) • x by
    funext i; exact mul_comm (x i) _,smul_smul]

theorem unique : Function.Injective turns := by
  intro p q h
  have he : rotM p.rep = rotM q.rep := congrArg Subtype.val h
  have ha := rot_fixed p.rep_ne_zero
  rw [he,action] at ha
  conv_lhs => rw [← p.mk_rep]
  conv_rhs => rw [← q.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
  refine ⟨(2:ℚ)⁻¹ * (2 / (q.rep ⬝ᵥ q.rep) * (q.rep ⬝ᵥ p.rep)),?_⟩
  rw [mul_smul,sub_eq_iff_eq_add.mp ha,← two_smul ℚ,inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]

theorem inverse (g : SO3) (hg : g ∈ Gam) (hi : IsInvol g) :
    ∃ p : S36, turns p.1 = g := by
  obtain ⟨x,hx,he⟩ := fixed hi
  obtain ⟨v,hp,hn,a,ha,h⟩ := integral_axis hx
  have heq : g = rot (rational v) hn := by
    rw [axis_turn hi hx he]
    apply Subtype.ext
    change rotM x = rotM _
    rw [h,rotM_smul _ ha]
  have hm := recover hp hn (heq ▸ hg)
  exact ⟨⟨Projectivization.mk ℚ (rational v) hn,v,hn,hp,rfl,hm⟩,(mk_turns hn).trans heq.symm⟩

abbrev Involutions := {g : SO3 // g ∈ Gam ∧ IsInvol g}

def bijection : S36 ≃ Involutions :=
  Equiv.ofBijective (fun p => ⟨turns p.1,rot_mem_Gam p.1 p.2,invol p.1⟩)
    ⟨fun _ _ e => Subtype.ext (unique (congrArg Subtype.val e)), by
      rintro ⟨g,hg,hi⟩
      obtain ⟨p,hp⟩ := inverse g hg hi
      exact ⟨p,Subtype.ext hp⟩⟩

theorem equiv_turns (p : S36) : (bijection p).val = turns p.val := rfl

theorem orth_iff (p q : Dir) :
    Projectivization.orthogonal p q ↔ p.rep ⬝ᵥ q.rep = 0 := by
  conv_lhs => rw [← p.mk_rep,← q.mk_rep]
  exact Projectivization.orthogonal_mk _ _

theorem commute {p q : Dir} (hne : p ≠ q) :
    Projectivization.orthogonal p q ↔ turns p * turns q = turns q * turns p := by
  rw [orth_iff]
  constructor
  · intro h
    have h' := (dotProduct_comm q.rep p.rep).trans h
    apply Subtype.ext
    change rotM p.rep * rotM q.rep = rotM q.rep * rotM p.rep
    simp only [rotM,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
      vecMulVec_mul_vecMulVec,h,h',zero_smul,vecMulVec_zero,smul_zero]
    abel
  · intro h
    have ht := trace_invol ((invol p).mul (invol q) (unique.ne hne) h)
    have hp : (rotM p.rep).trace = -1 := trace_invol (invol p)
    change (rotM p.rep * rotM q.rep).trace = -1 at ht
    rw [show rotM q.rep = _ from (rotM.eq_def q.rep),mul_sub,Matrix.mul_smul,
      mul_vecMulVec,mul_one,trace_sub,trace_smul,trace_vecMulVec,action,
      sub_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,hp] at ht
    have hn := dot_self_ne_zero q.rep_ne_zero
    have hn' := dot_self_ne_zero p.rep_ne_zero
    field_simp at ht
    nlinarith

end
end KSProbe.Axes
#print axioms KSProbe.Axes.bijection
#print axioms KSProbe.Axes.commute
