# The logarithmic order of the number of homotopy types of simplicial complexes

Tae Coshida · Theorem 1.1 · Lean 4.37.1 · MIT

the four conclusions of Theorem 1.1 of Tae Coshida, [Hexagon 2612.07427v5](https://hexagonmath.org/pdf/2612.07427v5), not the older partial realization/counting configuration or the weaker short-proof constant. The published v5 PDF (SHA-256 fcb02f752ada64e39514efbcc23fbc5557ccf605149252c73930df7fd30eeddf) labels the manuscript Version 4, Dec 28 and §1.6 names the singular and Vietoris proofs. Finite lower bound n≥27, liminf ≥ 3·2^-15 and limsup ≤1, Θ order, bounded double-log error. This is research-level preprint material; no claim of priority or independent human verification.

## Comparison target

`PalomarT.theorem_1_1` compares TChallenge with TSolution. The placeholder in the Challenge is intentional. The solution gives the singular proof and checks a separate Vietoris route. The source modules were ported from [lean-proofs](https://github.com/taecoshida/lean-proofs/tree/98f62ba729ab26ae601b9d91b8ba8b816223e2cd). An AI agent prepared the standalone project. The local Lean check is separate from the official mechanical preflight. No independent human review or Palomar approval is claimed.

Run `lake exe cache get`, then `lake build TChallenge TSolution`.
