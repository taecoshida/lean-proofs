# Counting homotopy types by allowing interference

Tae Coshida · Lean 4.37.1 · mathlib v4.37.1 · proof snapshot R1c

[Hexagon 2612.09971v1](https://hexagonmath.org/2612.09971v1) · [Zenodo v1](https://doi.org/10.5281/zenodo.25704825) · [Two-page note](paper/CountingHomotopyTypes.pdf) · [TeX](paper/CountingHomotopyTypes.tex) · [Statement](Build.lean) · [Kernel dependency check](Audit.log)

This separate note gives another proof of the asymptotic order in [Theorem 1.1 of the earlier paper](https://hexagonmath.org/2612.07427v3). Two growth rates let the construction tolerate contributions from earlier layers. The numerical bound is weaker. The earlier realization theorem is not a dependency.

The note cites v3 of the original paper. See also [the original paper, v4](https://hexagonmath.org/2612.07427v4). [Manuscript checksums](paper/SHA256SUMS) cover the TeX submitted to Hexagon and the local PDF deposited on Zenodo.

[Limit.lean](Limit.lean) derives `N.double_log_limit` from `N.neon`: the ratio of the base-two double logarithm of h(n) to n tends to 1. The [workflow](../.github/workflows/short-proof.yml) runs the same replay and prints the transitive axiom reports for both results. The original 49-file proof snapshot is unchanged apart from the replay instructions and manifest.

## Reproduce

With Lean and Lake installed, run `bash replay.sh` in this directory. For an offline run set MATHLIB_ROOT to an absolute path to a built copy of mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. If needed set PACKAGES to the directory containing its dependencies. The script checks the hashes and builds all 50 Lean files in a temporary directory. Expect `Neon short proof PASS`. Gates.lean may take several minutes. To regenerate the finite tables run `python3 gates.py | diff - Gates.lean`.

The actual homotopy quotient is used. For n ≥ 46 the proof constructs at least 2^(B(n−42)−1) types, where B(m) is the central binomial coefficient. N.neon gives the explicit logarithmic lower bound, the asymptotic order and the double logarithm estimate. Audit.lean checks the dependency graph and permits only propext, Classical.choice and Quot.sound. General homology, comparison and upper-bound material was adapted from [the earlier Lean development](https://github.com/taecoshida/lean-proofs/tree/003b60e982776fea652cf7a2a9f7adb146b3f813).

## Manuscript and code

The text was primarily AI-generated. AI tools contributed to the proof search, manuscript and formalization. Human checking and understanding cover part of the contribution. The formal verification concerns the Lean statements. It does not certify novelty or peer review. The manuscript files in paper/ are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

| R2 | R1c files and scope |
|---|---|
| Theorem | Build.lean, N.strong and N.neon. The antichain bound uses h_upper and dedekind_limit. |
| 1 | HomotopyTypes/Homology.lean, homology_iso. Cyclic.lean, R, E and K. The apex precedes auxiliary vertices (local i maps to global i+1) and the base. Homology index k denotes ordinary degree k−1 here. |
| 2 | Path.lean, Path.lists. Build.lean fixes m=n−42, r=floor(m/2), B(m) layers, L=B(m)−1 bits. |
| 3 | Base.lean and Gates.lean. The tables cover both parities and both bit values. The additional cross edge is assigned in every layer. |
| 4 | Geo, Link, Seq, Signs and Charge. The paper's E_i is the frame's B i. Its v and w are the normalized input and output pairs. The last layer runs with digit zero. The terminal triangle uses local vertex 8. |
| 5 | Zero.lean and Cyclic.lean, N.Frame.solve, toMod, cyclic, cardinal. All zero-sum boundaries are imposed. The quotient map preserves the exact order. Unit → ZMod is a single cyclic factor. |
| 6 | Separation, Recurrence, Bridge, Readout and Build. The same prefix inequalities separate words. Geometric summation abbreviates the inductive prefix estimates. Positive-degree integral comparison distinguishes the actual homotopy classes. |

The stronger finite bound and group realization results of [1] are outside the scope of the note. The construction retains the projection argument of §2 of [1]. The alternative proof uses triangular incidence and two rates of growth in place of isolating individual links by coloring.
