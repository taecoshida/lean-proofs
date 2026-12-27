# Line-sum systems over fixed alphabets

[AllThresholds](AllThresholds.lean) proves Theorem 1 of 2612.05144v3.
The relation `equality` specifies the critical ratio and `within` allows
any real upper bound. The maxima use the same finite search over heights
in all alphabets. The statement includes eventual attainment, the strict
regime and both Θ estimates with base-two logarithms. [TernaryPhase](TernaryPhase.lean)
and [TernaryTheta](TernaryTheta.lean) connect the original ternary array
statements to those maxima. The larger alphabets use the existing
four-axis construction with its longer sufficient dimension.

[SparseBound](SparseBound.lean) proves Theorem 9. For every q ≥ 3 the same
bound in terms of nonzero coefficient costs works. There is one mask
and one injective readout for all additive abelian groups in Type.
[MoreSymbols](MoreSymbols.lean) extends by zero and proves uniqueness in
both directions. [Present](Present.lean) derives a generator-preserving
isomorphism from the universal readout. The theorem also gives the map
on integral row quotients and isomorphism of the transpose cokernels.
For Corollary 11 the replay checks the general finite-generation theorem,
the binary classification and explicit attainment of both binary cases.
It checks the signed-copy obstruction as well.

Run `bash verification/alphabet.sh`. It builds the dependencies of
D6Main, GSharp and D16Threshold at the pinned [source revision](https://github.com/taecoshida/line-sum-palomar/tree/fb7ded25601b8bc5f2be2f593c15c7d9a68a91cf).
The sharper dimension of Lemma 8 remains outside this verification.
See also [Theorems 1B and 1C](../magnitudes/).
