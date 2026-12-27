# Ordered comparison and forcing on the pinned lattice

This folder formalizes parts of [2612.09049v1](https://hexagonmath.org/2612.09049v1). Rebuild with `bash verification/ordered.sh`. It includes the earlier [zero-gap result](../pins/).

## The comparison inequality

[OrderedBound](OrderedBound.lean) proves the ordered comparison of Section 2 for finite coordinate alphabets and a finite independent auxiliary variable, as used by the Bernoulli tests in the paper. Different coordinates can have different probabilities. Enumerating the sites by an injection from Fin n allows any prescribed order.

- [Resampling](Resampling.lean), [ProductLaw](ProductLaw.lean) and [Averaging](Averaging.lean) define the actual finite product law and coordinate integrals, then prove stationarity, the telescoping formula and factorization for earlier and later coordinates.
- [Orthogonality](Orthogonality.lean) and [Colors](Colors.lean) derive the second-moment estimates using the two lattice palettes. Tests may share auxiliary randomness. [Pairing](Pairing.lean) proves the energy pairing by a quadratic inequality.
- `Ordered.ordered_lattice` concludes (1−δ)² Var f ≤ ∑ᵢ E[aᵢ Varᵢ f] with the paper's δ and only finitely many active scales.

## Region and box bounds

[BinaryLaw](BinaryLaw.lean) derives the Bernoulli conditional variance p(1−p)(Δf)². [Forcing](Forcing.lean) gives the estimate for forcing all sites open when their predecessors enable each move. [Radial](Radial.lean) orders all free vertices of a cube by distance to the origin. [BoxMoves](BoxMoves.lean) checks the open-path permission with the tested site closed and the exterior closed. [FiniteBox](FiniteBox.lean) proves that for each cube of positive radius in positive dimension, with m free sites, the gap is at least pᵐ/m for p > 0.

The bound depends on the size of the box. Supercritical percolation estimates and a **volume-independent** positive gap are outside this proof.
