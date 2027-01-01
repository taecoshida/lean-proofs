# Counting homotopy types by allowing interference

Tae Coshida · Lean 4.37.1 · MIT

For n ≥ 46, log₂ h(n) is at least the central binomial coefficient divided by 2^43. The same coefficient gives the order of log₂ h(n), and the double logarithm differs from n − (log₂ n)/2 by a bounded term. The count uses homotopy equivalence of realizations. This proof via interference overlaps the asymptotic conclusions of 2612.07427 and has a weaker finite bound. It is not a claim of a new asymptotic rate.

[Preprint](https://hexagonmath.org/2612.09971) · [Pinned source](https://github.com/taecoshida/lean-proofs/blob/98f62ba729ab26ae601b9d91b8ba8b816223e2cd/allowing-interference/Build.lean)

The comparison target is `ShortCount.interference`. The hole in Claim.lean is intentional. Proof.lean supplies the proof. Run `lake exe cache get` and `lake build Claim Proof`. The official full workflow is a separate check.

AI prepared the module port, standalone statement and proof entry point from the existing AI-assisted Lean development. The complete historical model attribution is not established here. No independent human review or Palomar acceptance is claimed.
