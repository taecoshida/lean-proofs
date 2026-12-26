# Lean proofs

Lean 4 formalizations of results from preprints by Tae Coshida, most of them prepared for the
[Palomar](https://palomar-registry.org/) registry. Each folder is a separate Lean project with its
own toolchain, statements and metadata.

| Folder | Result | Preprint |
| --- | --- | --- |
| [kronecker-height](kronecker-height/) | Exact extremal heights of integer kernels under Kronecker products | [hexagon:2612.03617](https://hexagonmath.org/abs/2612.03617) |
| [pte-eleven](pte-eleven/) | Local minima of the size-eleven ideal Prouhet–Tarry–Escott constant at 2, 3, 5 and 7 | [hexagon:2612.03780](https://hexagonmath.org/abs/2612.03780) |
| [homotopy-types](homotopy-types/) | Prescribed torsion in the homology of simplicial complexes with few vertices | [hexagon:2612.07427v3](https://hexagonmath.org/2612.07427v3) |
| [kochen-specker-s3-6](kochen-specker-s3-6/) | Kochen–Specker colorability of the rational directions of norm 2ᵃ3ᵇ | [hexagon:2612.08086v1](https://hexagonmath.org/2612.08086v1) |

The preprints and the formalizations have not been peer reviewed by a human. AI systems did most of
the work; each project's README and, where present, `formalization.yaml` give the details.

The line-sum formalization is in [line-sum-palomar](https://github.com/taecoshida/line-sum-palomar).

Licence: MIT, except for [kochen-specker-s3-6](kochen-specker-s3-6/), which has its own licences (Apache 2.0 for the code,
CC BY 4.0 for the documentation).
