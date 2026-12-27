# Integer presentations for face exchanges

[GroupFamily](GroupFamily.lean) proves the algebraic construction in Section 3
of 2612.08098v1. Start with arbitrary finite abelian groups T and Gᵢ and the
prime-power layer inequalities. For positive k the permanent columns are
independent, their cokernel is ℤᵏ × T, and a constant choice of option i
in each slot presents Gᵢ. Every transversal is injective with finite cokernel.
[FromProfile](FromProfile.lean) also treats zero slots.

[InvariantFactors](InvariantFactors.lean) sorts the prime exponents and groups
them by the Chinese remainder theorem. [CyclicWidths](CyclicWidths.lean)
and [IndexedFactors](IndexedFactors.lean) establish the divisibility criterion.
[SlotData](SlotData.lean) puts the free generator first and the optional column
last. [SlotSmith](SlotSmith.lean) gives explicit unimodular operations for the
Smith diagonal with the factors in reverse divisibility order and a final one.
[SlotGroup](SlotGroup.lean), [Permanent](Permanent.lean) and
[Transversal](Transversal.lean) identify the groups.

Run `bash verification/slots.sh`. The proof concerns integral presentations.
The general construction by simplices, including its capacity bound,
is a separate step. For the simplicial direct-summand case see [removal](../removal/).
