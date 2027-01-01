module
public import Cut
@[expose] public section

noncomputable section
namespace OB
open Finset
variable {V T I : Type} [Fintype V] [DecidableEq V] [Fintype T]
/- Vanishing of reduced H0 of a nonempty complete graph on S. A chain
supported on the edges vo has prescribed boundary. A possible loop at o
is zero and may be dropped. Works over Z and Q. -/
omit [Fintype V] in
theorem connected {R : Type} [AddCommGroup R] (S : Finset V) (ne : S.Nonempty)
    (w : V → R) (support : ∀ v, v ∉ S → w v = 0) (aug : ∑ v ∈ S, w v = 0) :
    ∃ o ∈ S, ∀ u, (∑ v ∈ S, ((if u = v then w v else 0) -
      (if u = o then w v else 0))) = w u := by
  obtain ⟨o,ho⟩ := ne
  refine ⟨o,ho,fun u => ?_⟩
  rw [sum_sub_distrib,sum_ite_eq,sum_ite_irrel,aug,sum_const_zero]
  by_cases h : u ∈ S <;> simp [h, support]

theorem clear [Fintype I] (x : I → ℚ) :
    ∃ (m : ℕ) (a : I → ℤ), 0 < m ∧ ∀ i, (a i : ℚ) = m*x i := by
  let m := ∏ i, (x i).den
  have div (i) : (x i).den ∣ m := dvd_prod_of_mem (fun j => (x j).den) (mem_univ i)
  choose c hc using div
  refine ⟨m,fun i => (c i : ℤ)*(x i).num,prod_pos (fun i _ => (x i).den_pos),?_⟩
  intro i
  have nz : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast (x i).den_ne_zero
  have eq := (div_eq_iff nz).mp (x i).num_div_den
  rw [hc i,Int.cast_mul,Int.cast_natCast, Nat.cast_mul,eq]
  ring

namespace Complex
variable (X : Complex V T)
def dq (x : T → ℚ) (u v : V) := ∑ t, x t * (X.column t u v : ℚ)
def QCycle (z : V → V → ℚ) :=
  (∀ u v, z u v = -z v u) ∧ (∀ u, ∑ v, z u v = 0)
def QTree :=
  (∀ x, X.dq x = 0 → x = 0) ∧ (∀ z, QCycle z → ∃ x, X.dq x = z)

omit [Fintype V] in
theorem cast_boundary (x : T → ℤ) (u v : V) :
    (X.boundary x u v : ℚ) = X.dq (fun t => (x t : ℚ)) u v := by
  simp [boundary,dq]

theorem onto_multiple (tree : X.Tree) (z : cycles (univ : Finset V)) :
    ∃ (r : ℕ) (x : T → ℤ), 0 < r ∧ X.A x = r • z := by
  let F := LinearMap.range X.A
  have h : Finite ((cycles (univ : Finset V)) ⧸ F) := by
    have t := tree.2
    unfold H at t
    rw [X.full_range] at t
    exact t
  let a : (cycles (univ : Finset V)) ⧸ F := Submodule.Quotient.mk z
  have e := addOrderOf_nsmul_eq_zero a
  have r : addOrderOf a • z ∈ F := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact e
  obtain ⟨x,hx⟩ := r
  exact ⟨_,x,addOrderOf_pos a,hx⟩

theorem rational (tree : X.Tree) : X.QTree := by
  constructor
  · intro x hx
    obtain ⟨m,a,h,ha⟩ := clear x
    have zero : X.boundary a = X.boundary 0 := by
      funext u v
      apply Rat.intCast_inj.mp
      rw [cast_boundary,cast_boundary]
      have ht := congrFun (congrFun hx u) v
      change X.dq x u v = 0 at ht
      simp only [dq,ha,mul_assoc,← mul_sum] at *
      rw [ht]; simp
    have e := tree.1 zero
    funext t
    have he := ha t
    rw [e,Pi.zero_apply,Int.cast_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast h.ne')
  · intro z hz
    obtain ⟨m,a,h,ha⟩ := clear (fun i : V × V => z i.1 i.2)
    let v := fun i j => a (i,j)
    have cv (i j) : (v i j : ℚ) = m * z i j := ha (i,j)
    have mem : v ∈ cycles (univ : Finset V) := by
      refine ⟨fun i j => ?_,fun i => ?_,by simp⟩
      · apply Rat.intCast_inj.mp
        rw [Int.cast_neg,cv,cv,hz.1 i j,mul_neg]
      · apply Rat.intCast_inj.mp
        rw [Int.cast_sum,Int.cast_zero]
        simp_rw [cv,← mul_sum,hz.2,mul_zero]
    obtain ⟨r,x,hr,hx⟩ := X.onto_multiple tree ⟨v,mem⟩
    have eq : X.boundary x = r • v := congrArg Subtype.val hx
    have nz : (r : ℚ) * m ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') (by exact_mod_cast h.ne')
    refine ⟨fun t => (x t : ℚ) / ((r : ℚ)*m),?_⟩
    funext i j
    have e := X.cast_boundary x i j
    rw [eq,Pi.smul_apply,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,cv] at e
    unfold dq at *
    simp_rw [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← e,← div_eq_mul_inv]
    apply (div_eq_iff nz).mpr
    ring
end Complex
end OB
