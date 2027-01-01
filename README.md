# Infinite-volume spectral gap for a pinned source

Tae Coshida · Lean 4.37.1 · MIT

In dimension d ≥ 2 with 0 < p < 1, above the site percolation threshold a single positive lower bound on the variational gap works for every nonempty finite pin set. If the probability of an infinite open cluster at the origin is zero, each such gap vanishes. The test functions are cylinders and pin values are overwritten. The finite-box assertion is omitted, and this does not decide critical percolation.

[Preprint](https://hexagonmath.org/2612.09049) · [Pinned source](https://github.com/taecoshida/lean-proofs/blob/98f62ba729ab26ae601b9d91b8ba8b816223e2cd/shore/PinnedGap.lean)

The comparison target is `PinTest.infiniteGap`. The hole in Claim.lean is intentional. Proof.lean supplies the proof. Run `lake exe cache get` and `lake build Claim Proof`. The official full workflow is a separate check.

AI prepared the module port, standalone statement and proof entry point from the existing AI-assisted Lean development. The complete historical model attribution is not established here. No independent human review or Palomar acceptance is claimed.
