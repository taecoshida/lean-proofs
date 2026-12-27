import Rotor
import PrimitiveVector
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


abbrev V3 := Fin 3 → ℚ
def first : V3 := Pi.single 0 1

theorem flips {g : SO3} (h : g.val *ᵥ first = -first) : IsInvol g := by
  have k : g.valᵀ *ᵥ first = -first := by
    apply neg_injective
    rw [neg_neg]
    rw [← mulVec_neg,← h,mulVec_mulVec,SO3.transpose_mul,one_mulVec]
  rw [first,mulVec_single_one] at h k
  have h00 : g.val 0 0 = -1 := by simpa [col] using congrFun h 0
  have h10 : g.val 1 0 = 0 := by simpa [col] using congrFun h 1
  have h20 : g.val 2 0 = 0 := by simpa [col] using congrFun h 2
  have h01 : g.val 0 1 = 0 := by simpa [col] using congrFun k 1
  have h02 : g.val 0 2 = 0 := by simpa [col] using congrFun k 2
  have hd : g.val.det = 1 := (mem_specialOrthogonalGroup_iff.mp g.2).2
  have ha : g.valᵀ = g.val.adjugate := by
    calc
      _ = g.valᵀ * (g.val * g.val.adjugate) := by rw [mul_adjugate,hd,one_smul,mul_one]
      _ = _ := by rw [← mul_assoc,SO3.transpose_mul,one_mul]
  rw [adjugate_fin_three] at ha
  have h21 : g.val 2 1 = g.val 1 2 := by
    simpa [h00,h02] using congrArg (fun M : M3 => M 1 2) ha
  have hs : g.valᵀ = g.val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h01,h02,h10,h20,h21]
  constructor
  · intro e
    rw [e] at h00
    change (1:M3) 0 0 = -1 at h00
    norm_num at h00
  exact Subtype.ext (show g.val * g.val = 1 from by simpa only [hs] using SO3.transpose_mul g)

theorem sameLength (g : SO3) (x : V3) :
    (g.val *ᵥ x) ⬝ᵥ (g.val *ᵥ x) = x ⬝ᵥ x := by
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,SO3.transpose_mul,one_mulVec]

theorem bisector (u v : V3) (h : u ⬝ᵥ u = v ⬝ᵥ v) :
    ∃ w : V3, w ≠ 0 ∧ rotM w *ᵥ u = -v := by
  by_cases he : u = v
  · subst u
    by_cases hx : v 0 = 0 ∧ v 1 = 0
    · refine ⟨first,by decide +kernel,?_⟩
      funext i
      fin_cases i <;> norm_num [rotM,vecMulVec_apply,first,mulVec,dotProduct,Fin.sum_univ_three,hx.1,hx.2]
    let w : V3 := ![-v 1,v 0,0]
    have hw : w ≠ 0 := fun e => hx ⟨by simpa [w] using congrFun e 1,
      by simpa [w] using congrFun e 0⟩
    have ho : w ⬝ᵥ v = 0 := by simp [w,dotProduct,Fin.sum_univ_three];ring
    refine ⟨w,hw,?_⟩
    rw [rotM,sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec,ho]
    simp
  have hn := sub_ne_zero.mpr he
  refine ⟨u-v,hn,?_⟩
  have hs : (2/((u-v) ⬝ᵥ (u-v))) * ((u-v) ⬝ᵥ u) = 1 := by
    rw [div_mul_eq_mul_div,div_eq_iff (dot_self_ne_zero hn)]
    simp only [dotProduct_sub,sub_dotProduct,h,dotProduct_comm v u]
    ring
  rw [rotM,sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  rw [show MulOpposite.op ((u-v) ⬝ᵥ u) • (u-v) = ((u-v) ⬝ᵥ u) • (u-v) by
    funext i; exact mul_comm ((u-v) i) _]
  rw [smul_smul,hs,one_smul]
  abel

theorem two_turns (g : SO3) :
    ∃ (u v : V3) (hu : u ≠ 0) (hv : v ≠ 0), g = rot u hu * rot v hv := by
  obtain ⟨u,hu,he⟩ := bisector _ _ (sameLength g first)
  have hi : IsInvol (rot u hu * g) := by
    apply flips
    change (rotM u * g.val) *ᵥ first = -first
    rwa [← mulVec_mulVec]
  obtain ⟨v,hv,hf⟩ := Axes.fixed hi
  refine ⟨u,v,hu,hv,?_⟩
  rw [← Axes.axis_turn hi hv hf,← mul_assoc,(rot_isInvol hu).2,one_mul]

#print axioms two_turns
end
end KSProbe.BT
