# Prescribed intersections for simultaneous face exchange

Tae Coshida · Lean 4.37.1 · MIT

For a nontrivial finite index set, finite abelian groups Gᵢ and T, d ≥ 2 and n ≥ d+4 under the explicit budget bound, trees on n vertices realizing the Gᵢ can share all but k top faces and have intersection homology ℤ^k × T exactly when each prime-power layer dimension of Gᵢ lies between the corresponding dimension for T and that dimension plus k. Uses reduced integral chains in degree d−1. No assertion without the budget bound.

[Preprint](https://hexagonmath.org/2612.08098) · [Pinned source](https://github.com/taecoshida/lean-proofs/blob/98f62ba729ab26ae601b9d91b8ba8b816223e2cd/schedule/CompleteFamily.lean)

The comparison target is `ExchangeTest.criterion`. The hole in Claim.lean is intentional. Proof.lean supplies the proof. Run `lake exe cache get` and `lake build Claim Proof`. The official full workflow is a separate check.

AI prepared the module port, standalone statement and proof entry point from the existing AI-assisted Lean development. The complete historical model attribution is not established here. No independent human review or Palomar acceptance is claimed.
