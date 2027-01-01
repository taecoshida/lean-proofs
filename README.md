# A Kochen–Specker coloring on S₃(6)

Tae Coshida · Lean 4.37.1 · MIT

A direction in the rational projective plane is admitted when it has a primitive integral representative with squared norm 2^a 3^b for natural a,b. There is a binary coloring with exactly one 1 in every orthogonal triple. This does not address arbitrary denominators or the full real sphere.

[Preprint](https://hexagonmath.org/2612.08086) · [Pinned source](https://github.com/taecoshida/lean-proofs/blob/98f62ba729ab26ae601b9d91b8ba8b816223e2cd/kochen-specker-s3-6/PHYSICS_NOGO_C01_LEAN_R2_MAIN.lean)

The comparison target is `DirectionTest.existsColoring`. The hole in Claim.lean is intentional. Proof.lean supplies the proof. Run `lake exe cache get` and `lake build Claim Proof`. The official full workflow is a separate check.

AI prepared the module port, standalone statement and proof entry point from the existing AI-assisted Lean development. The complete historical model attribution is not established here. No independent human review or Palomar acceptance is claimed.
