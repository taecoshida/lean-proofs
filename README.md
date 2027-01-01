# Analog and distributional category and sequential complexity

Tae Coshida · Lean 4.37.1 · MIT

For a metric space X the two normalized category costs agree at every basepoint, and the sequential motion costs agree for every r at least two. The costs take values in Option ℕ, with none for no finite bound. The quotient side uses the final topology of weighted lists. The other side uses the two-sided enlargement test on finite laws. This selects KW.knudsen_weinberger in the formal model. Identification with all conventions in the literature, examples and further generalizations are outside this claim.

[Preprint](https://hexagonmath.org/2612.09681) · [Pinned source](https://github.com/taecoshida/knudsen-weinberger/blob/ddc04c0cf9cdc3ca6eab1bf033ce9af7708ec797/lean/KWComplete.lean)

The comparison target is `PalomarKW.comparePaths`. The hole in Claim.lean is intentional. Proof.lean supplies the proof. Run `lake exe cache get` and `lake build Claim Proof`. The official full workflow is a separate check.

AI prepared the module port, standalone statement and proof entry point from the existing AI-assisted Lean development. The complete historical model attribution is not established here. No independent human review or Palomar acceptance is claimed.
