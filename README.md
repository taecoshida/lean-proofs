# Vertex limits along direct powers of finite abelian groups

Tae Coshida · Lean 4.37.1 · MIT

For a finite nontrivial abelian group G and dimension d at least two, the minimum vertex count for r copies of G divided by (r log₂ |G|)^(1/d) tends to (d!/γ)^(1/d). The two choices of γ are suprema of the direct-power rates for torsion realization and rationally acyclic full-skeleton realization respectively. Each is positive and bounded by the maximal torsion density μ. This is the direct-power proposition, excluding the lower-envelope argument.

[Preprint](https://hexagonmath.org/2612.08097) · [Pinned source](https://github.com/taecoshida/lean-proofs/blob/98f62ba729ab26ae601b9d91b8ba8b816223e2cd/powers/PowerLimit.lean)

The comparison target is `PowerTest.direct`. The hole in Claim.lean is intentional. Proof.lean supplies the proof. Run `lake exe cache get` and `lake build Claim Proof`. The official full workflow is a separate check.

AI prepared the module port, standalone statement and proof entry point from the existing AI-assisted Lean development. The complete historical model attribution is not established here. No independent human review or Palomar acceptance is claimed.
