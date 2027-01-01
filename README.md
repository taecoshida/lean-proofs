# Finite families sharing a common homology deck

Tae Coshida · Lean 4.37.1 · MIT

For every finite family of finite abelian groups and every sufficiently large vertex count there are two-dimensional trees realizing those groups in first homology. Proper induced first homology is torsion-free. Nonempty proper vertex subsets can be matched pairwise preserving size, first homology and vanishing second homology. This is an integral chain model with complete one-skeleton. Quantitative optimality is outside this claim.

[Preprint](https://hexagonmath.org/2612.09051) · [Pinned source](https://github.com/taecoshida/lean-proofs/blob/98f62ba729ab26ae601b9d91b8ba8b816223e2cd/multi/CommonFamily.lean)

The comparison target is `DeckTest.common`. The hole in Claim.lean is intentional. Proof.lean supplies the proof. Run `lake exe cache get` and `lake build Claim Proof`. The official full workflow is a separate check.

AI prepared the module port, standalone statement and proof entry point from the existing AI-assisted Lean development. The complete historical model attribution is not established here. No independent human review or Palomar acceptance is claimed.
