module
public import ProjectionLaw
@[expose] public section

open Finset Ordered
open scoped Classical
namespace Unpin
noncomputable section
variable {n k d : ℕ} {U : Type} [Fintype U] {a : Fin n → Obs n Bool U} (p : unitInterval) (q : Prob U)


open PinnedSource BoxTransfer
variable {r V : ℕ}

/-- The input concerns finitely many events on each large box. The alphabet
of auxiliary randomness and the number of tests may vary with the box. -/
def certified (d r V : ℕ) (p : unitInterval) :=
  m d r ≤ V ∨ ∃ (e : Fin (m d r) ↪ Site d) (k : ℕ), Set.range e = freeBox d r ∧
    connectedOrder e ∧ k ≤ m d r ∧ k ≤ V ∧
    ∃ (U K : Type) (_ : Fintype U) (_ : Fintype K) (q : Prob U), Nonempty (Tests p q e k V K)

theorem certified_box (hp : 0 < (p:ℝ)) (hV : 0 < V) (h : certified d r V p) :
    onBox d r p (rate p V) := by
  rcases h with h|⟨e,k,he,ho,hk,hv,U,K,hU,hK,q,⟨T⟩⟩
  · obtain ⟨e,he,ho⟩ := ordering d r
    refine ⟨e,he,fun f => ?_⟩
    have hy : 0 ≤ box_variance p f := square _ _ _
    have hen : 0 ≤ box_energy p e f :=
      sum_nonneg (s:=univ) fun i _ => term_pos p point (allowed_order ho).1 (fun x => f x.1) i
    have hc : 0 ≤ factor p V := by unfold factor; positivity
    rw [rate,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (box_energy _ _ _)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le p.property.2 h) hy).trans
      ((poincare ho p f).trans (mul_le_mul_of_nonneg_right ?_ hen))
    have hm : (m d r:ℝ) ≤ V := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α:=ℝ) V]
  exact ⟨e,he,test_box p q hp hV T ho hk hv⟩

theorem gap_of_tests (hd : 1 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (hV : 0 < V) (h : ∀ R, ∃ r, R ≤ r ∧ certified d r V p)
    {S : Finset (Site d)} (hs : S.Nonempty) : rate p V ≤ gap S p := by
  refine gap_bound p hd hp hp' ?_ hs
  intro R
  obtain ⟨r,hr,hc⟩ := h R
  exact ⟨r,hr,certified_box p hp hV hc⟩

theorem uniform_gap (hd : 1 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (hV : 0 < V) (h : ∀ r, 1 ≤ r → certified d r V p) :
    ∃ a : ℝ, 0 < a ∧ (∀ r, 1 ≤ r → onBox d r p a) ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p :=
  ⟨rate p V,rate_pos p hp hV,fun r hr => certified_box p hp hV (h r hr),
    fun _ hs => gap_of_tests p hd hp hp' hV (fun R => ⟨R+1,by omega,h _ (by omega)⟩) hs⟩

#print axioms rate_pos
#print axioms certified_box
#print axioms gap_of_tests
#print axioms uniform_gap
end
end Unpin
