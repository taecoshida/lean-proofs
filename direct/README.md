# Direct dimension for line sums on at least four symbols

[**Lemma 8 of 2612.05144v3**](https://hexagonmath.org/2612.05144v3) is proved in [LemmaEight.lean](LemmaEight.lean). Run `bash verification/direct.sh` from the repository root. The build uses the same pinned Lean version and upstream project as the [other alphabet results](../alphabet/).

For q ≥ 4 and n ≥ 0, put r = ⌊(q−1)/2⌋ and b = r·2ⁿ. The assertion `GQ.Direct.lemma_eight` gives a primitive integral circuit in exactly

    10 + ⌈log₂ q⌉ + ⌈log₂(n+1)⌉ + ⌈log₂(n+2)⌉

axes. Its nonzero magnitudes are precisely b and b + 2^(n−i) for 0 ≤ i ≤ n. Here `Magnitudes` checks both inclusions using the original [recurrence vector](https://github.com/taecoshida/line-sum-palomar/blob/fb7ded25601b8bc5f2be2f593c15c7d9a68a91cf/GRecurrence.lean). The circuit condition concerns all rational arrays supported on the same cells or a subset of them. The dimension is sufficient. No assertion of minimality is made.

- `direct_realization` works for any signed q-slot system with a primitive integral solution of full support spanning the rational kernel. There is no restriction on repetitions of variables.
- `direct_growth` gives the exact profile for n = 2ᵏ−1 in every dimension D ≥ 11 + ⌈log₂ q⌉ + 2k.
- `direct_lower` derives the corresponding bound 2^(2^k) on the critical maximum.

The proof uses four local axes from the generalized tile, three parity-extended binary address blocks, two separating axes and one matching axis. [SlotOverlap](SlotOverlap.lean) and [SlotProbes](SlotProbes.lean) control both contacts of an occurrence, including the slot-dependent sign. [ShortSpan](ShortSpan.lean) and [DirectGlue](DirectGlue.lean) recover the original kernel from any supported solution.

The address, separation, layer and matching proofs adapt the Q4 files of [line-sum-palomar](https://github.com/taecoshida/line-sum-palomar/tree/fb7ded25601b8bc5f2be2f593c15c7d9a68a91cf) to arbitrary q. They use the [same MIT licence and copyright](../LICENSE).
