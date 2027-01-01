module
public import OrdinaryGap
public import LinkProbability
public import PolynomialTail
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


open BoxTransfer MeasureTheory

/-- The two ordinary Bernoulli site percolation tails from the local
uniqueness input of the paper, uniform in the center. -/
def S1 (d : ℕ) (p : unitInterval) : Prop :=
  ∀ m : ℕ, ∀ C : ℝ, 0 < C → ∃ R : ℕ, ∀ r ≥ R, ∀ x : Site d,
    C * (r:ℝ)^m * miss p x r ≤ 1 ∧ C * (r:ℝ)^m * apart p x r ≤ 1

theorem links_of_S1 (h : S1 d p) : ∃ k, 8 ≤ k ∧ ordinary (scheme d) k p := by
  obtain ⟨R,hR⟩ := h (d+4) (multiplier d) (by unfold multiplier; positivity)
  refine ⟨64*(R+1),by omega,?_⟩
  intro j hj x y hy a b ha ha' hb hb'
  have hj' : 64 ≤ j := by omega
  have h₁ := fit hj' (show j ≤ 64*(a/32) by omega) (show 0 ≤ miss p x (a/32)
    from measureReal_nonneg) (hR _ (by omega) x).1
  have h₂ := fit hj' (show j ≤ 64*(b/32) by omega) (show 0 ≤ miss p y (b/32)
    from measureReal_nonneg) (hR _ (by omega) y).1
  have h₃ := fit hj' (show j ≤ 64*(wide a b) by unfold wide;omega)
    (show 0 ≤ apart p x (wide a b) from measureReal_nonneg) (hR _ (by unfold wide;omega) x).2
  exact (union_bound p hj' hy ha ha' hb hb').trans (by linarith only [h₁,h₂,h₃])

theorem local_uniqueness_gap (hd : 1 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (h : S1 d p) :
    ∃ a : ℝ, 0 < a ∧ (∀ r, 1 ≤ r → onBox d r p a) ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p := by
  obtain ⟨k,hk,ho⟩ := links_of_S1 p h
  exact gap_from_links p (scheme d) hd hp hp' hk ho

def critical (d : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ q : unitInterval, x = (q:ℝ) ∧ 0 < theta d q}

def bernoulli_input (d : ℕ) : Prop :=
  ∀ q : unitInterval, critical d < (q:ℝ) → (q:ℝ) < 1 → S1 d q

theorem pinned_source (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (h : bernoulli_input d) :
    (critical d < (p:ℝ) → ∃ a : ℝ, 0 < a ∧ (∀ r, 1 ≤ r → onBox d r p a) ∧
      ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p) ∧
    (theta d p = 0 → ∀ S : Finset (Site d), S.Nonempty → gap S p = 0) :=
  ⟨fun ht => local_uniqueness_gap p (by omega) hp hp' (h p ht hp'),
    fun ht S _ => zero_gap (by omega) S p hp hp' ht⟩

#print axioms links_of_S1
#print axioms local_uniqueness_gap
#print axioms pinned_source
end
end Links
