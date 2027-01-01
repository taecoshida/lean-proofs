module
public import Fast
@[expose] public section

/-! Nonexistence of a universal asymptotic constant for each fixed
d ≥ 6, over all finite nontrivial abelian groups ordered by size. -/
open Real Filter Topology HomotopyTypes HomotopyTypes.Blocks VertexCost
namespace Kalai
noncomputable section

structure GroupSample where
  carrier : Type
  group : AddCommGroup carrier
  fin : Finite carrier
  nt : Nontrivial carrier

attribute [instance] GroupSample.group GroupSample.fin GroupSample.nt

def byOrder : Filter GroupSample := comap (fun G => Nat.card G.carrier) atTop
def normalized (q : Bool) (d : ℕ) (G : GroupSample) :=
  (cost q d G.carrier:ℝ) / x d G.carrier

theorem often {P : GroupSample → Prop}
    (h : ∀ N : ℕ, ∃ G : GroupSample, N < Nat.card G.carrier ∧ P G) :
    ∃ᶠ G in byOrder, P G := by
  rw [byOrder,frequently_comap,frequently_atTop]
  intro n
  obtain ⟨G,hn,hp⟩ := h n
  exact ⟨_,hn.le,G,rfl,hp⟩

theorem often_slow (q : Bool) {d : ℕ} (hd : 6 ≤ d) :
    ∃ᶠ G in byOrder, base d ≤ normalized q d G := by
  apply often
  intro N
  let G := Fin (N+1) → ZMod 2
  refine ⟨⟨G,inferInstance,inferInstance,inferInstance⟩,?_,elementary_normalized q hd _⟩
  change N < Nat.card (Fin (N+1) → ZMod 2)
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.lt_succ_self N |>.trans Nat.lt_two_pow_self

theorem often_fast (q : Bool) {d : ℕ} (hd : 6 ≤ d) {a : ℝ} (ha : 0 < a) (hlt : a < L d) :
    ∃ᶠ G in byOrder, normalized q d G ≤ fast d a := by
  apply often
  intro N
  obtain ⟨n,T,ht,hc,hu⟩ := high_order (by omega : 1 ≤ d) ha hlt N
  let G := Homology T d
  have hp : 1 < Nat.card G := by change 1 < Nat.card (Homology T d); omega
  have : Finite G := (Nat.card_pos_iff.mp (zero_lt_one.trans hp)).2
  let := Fintype.ofFinite G
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by rwa [← Nat.card_eq_fintype_card])
  refine ⟨⟨G,inferInstance,inferInstance,inferInstance⟩,?_,normalized_upper (by omega) ha G ht hu q⟩
  exact (Nat.lt_succ_self N).trans hc

theorem uniform_bound (q : Bool) {d : ℕ} (hd : 6 ≤ d) (G : GroupSample) :
    0 ≤ normalized q d G ∧ normalized q d G ≤ 421*d := by
  have hd' : 2 ≤ d := by omega
  have h := absolute_upper G.carrier hd'
  have hx : 0 < x d G.carrier := zero_lt_one.trans_le (x_ge _ _)
  have hc : cost q d G.carrier ≤ tree d G.carrier := by
    cases q
    · exact (minima G.carrier hd').2.2.1
    · exact le_rfl
  exact ⟨div_nonneg (Nat.cast_nonneg _) hx.le,(div_le_iff₀ hx).mpr ((Nat.cast_le.mpr hc).trans h)⟩

theorem separation {d : ℕ} (hd : 6 ≤ d) (q : Bool) :
    liminf (normalized q d) byOrder < limsup (normalized q d) byOrder := by
  obtain ⟨a,ha,hlt,hgap⟩ := strict_gap hd
  have hu := isBoundedUnder_of_eventually_le (f:=byOrder) (u:=normalized q d)
    (Eventually.of_forall (fun G => (uniform_bound q hd G).2))
  have hl := isBoundedUnder_of_eventually_ge (f:=byOrder) (u:=normalized q d)
    (Eventually.of_forall (fun G => (uniform_bound q hd G).1))
  exact lt_of_le_of_lt (liminf_le_of_frequently_le (often_fast q hd ha hlt) hl)
    (hgap.trans_le (le_limsup_of_frequently_le (often_slow q hd) hu))

theorem no_limit {d : ℕ} (hd : 6 ≤ d) (q : Bool) :
    ¬ ∃ C : ℝ, Tendsto (normalized q d) byOrder (𝓝 C) := by
  have : byOrder.NeBot := ⟨by
    intro he
    have h := often_slow q hd
    rw [he] at h
    exact h (by simp)⟩
  rintro ⟨C,h⟩
  have hs := separation hd q
  rw [h.liminf_eq,h.limsup_eq] at hs
  exact lt_irrefl C hs
end
end Kalai
#check Kalai.separation
#print axioms Kalai.separation
#print axioms Kalai.no_limit
