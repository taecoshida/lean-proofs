module
public import AllTracks
public import FixedPair
@[expose] public section

/-! Statements with no geometric or analytic input hypotheses. -/
open HomotopyTypes HomotopyTypes.Blocks Layers VertexCost Real Filter Topology
namespace SingleSlot.Complete
open SingleSlot.Quantitative
noncomputable section
variable {I : Type} [Fintype I] [Nontrivial I] {n d k : ℕ}
variable (T : Type) [AddCommGroup T] [Finite T] (G : I → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]

theorem fixed_joint (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hb : budget G k ≤ Registers.constant (Fintype.card I) * (n-2).choose d)
    (ht : compatible T G k) : ∃ (Y : Faces n) (e : Options n k I), Joint d T G Y e :=
  Quantitative.from_tracks T G (tracks I) hd hn hb ht

theorem fixed_criterion (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hb : budget G k ≤ Registers.constant (Fintype.card I) * (n-2).choose d) :
    prescribed T G d k n ↔ compatible T G k :=
  Quantitative.fixed_criterion T G (tracks I) hd hn hb

theorem fixed_deficit (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hb : budget G (diameter G) ≤ Registers.constant (Fintype.card I) * (n-2).choose d) :
    IsLeast {k | overlap G d k n} (diameter G) :=
  Quantitative.fixed_deficit G (tracks I) hd hn hb

variable (A H : Type) [AddCommGroup A] [AddCommGroup H] [Finite A] [Finite H]

theorem fixed_pair (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hsize : 1 + (dist A H:ℝ) + (logSize A + logSize H) ≤
      Registers.constant 2 * (n-2).choose d) :
    solved (Fin n) d A H ∧ cubeAt A H d n :=
  Quantitative.fixed_pair A H (tracks Bool) hd hn hsize

variable (j : I) [Nontrivial (G j)]

theorem price_bound (hd : 2 ≤ d)
    (hj : ∀ i, logSize (G i) ≤ logSize (G j)) :
    (minimum G d:ℝ) ≤ multiplier I d * (alpha d (G j)*d) :=
  Quantitative.price_bound G j (tracks I) hd hj

theorem order_bounds (hd : 2 ≤ d)
    (hj : ∀ i, logSize (G i) ≤ logSize (G j)) :
    0 < (d:ℝ) / (VertexCost.loss d * exp 1) ∧ 0 < multiplier I d * d ∧
    ((d:ℝ) / (VertexCost.loss d * exp 1)) * x d (G j) ≤ minimum G d ∧
    (minimum G d:ℝ) ≤ (multiplier I d * d) * x d (G j) :=
  Quantitative.order_bounds G j (tracks I) hd hj

theorem uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : I → Type) [∀ i, AddCommGroup (H i)]
      [∀ i, Finite (H i)] (t : I) [Nontrivial (H t)],
      (∀ i, logSize (H i) ≤ logSize (H t)) →
      |(minimum H d:ℝ)/(alpha d (H t)*d)-1| < ε :=
  Quantitative.uniform (tracks I) ε hε

end
end SingleSlot.Complete
#print axioms SingleSlot.Complete.fixed_joint
#print axioms SingleSlot.Complete.fixed_criterion
#print axioms SingleSlot.Complete.fixed_deficit
#print axioms SingleSlot.Complete.fixed_pair
#print axioms SingleSlot.Complete.price_bound
#print axioms SingleSlot.Complete.order_bounds
#print axioms SingleSlot.Complete.uniform
