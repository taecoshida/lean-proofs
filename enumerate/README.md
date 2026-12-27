# Selecting compatible colorings without a choice function

The remark after Proposition 5.3 of [2612.08086v1](https://hexagonmath.org/2612.08086v1)
describes using the first suitable coloring. [Rules.glue](GlueRules.lean)
implements that step, through the global group coloring, with no dependency
on `Classical.choice`. Its axiom report lists only `propext` and `Quot.sound`.

## Inputs and proof

The theorem takes a group action, the two finite tables at orbit representatives,
a listing of group elements with orbit tags that covers the vertices, decidable
equalities, adjacency and vertex kinds, and the geometric and local facts
listed in `Rules`. These include depths, existence of parents, the fixed-point
and overlap lemmas, and E1–E3. No function choosing a parent, a representative,
an extending coloring or a fixed point is assumed.

1. [FiniteSearch](FiniteSearch.lean) constructs least-witness search directly
   by recursion from a proof of termination. [FirstTable](FirstTable.lean)
   uses this to select representatives and parents. Every transported
   involution list is proved exact.
2. [LocalSearch](LocalSearch.lean) tests the finite assignments in order with
   false preceding true. [FirstSuccess](FirstSuccess.lean) proves rejection of
   every earlier candidate. [FirstColor](FirstColor.lean) verifies the recursion
   on depth, including consistency on overlaps beyond adjacent vertices.
3. [FirstFixed](FirstFixed.lean) reads the result at the first fixed vertex
   and checks each commuting triple. [GlueRules](GlueRules.lean) assembles
   these steps from the extension properties.

## Application and scope

[CosetLists](CosetLists.lean) uses the actual nine and seven involutions in
the octahedral and dihedral tables and proves the existence of an enumeration.
[CosetRules](CosetRules.lean) verifies the inputs for the original coset graph
and derives `KSProbe.T1Statement` again. [CheckSearch](CheckSearch.lean)
inspects the transitive dependencies of the proof. It requires the new search
and rejects the original global gluing theorems.

**The complete projective-space theorem still depends on classical choice.**
Even the definition of `KSProbe.T1Statement` has this dependency in the
original Lean encoding. It is also present in the concrete Mathlib setup.
The result concerning choice applies to the selection and gluing theorem
with the stated inputs. It does not certify a choice-free development of
the underlying geometry.

Run `bash verification/enumerate.sh`. The replay checks both the general
and concrete declarations with separate axiom requirements. This code adapts
the original R1 tree proof by Tae Coshida with AI assistance.
[Apache 2.0 for code](../kochen-specker-s3-6/LICENSE) and
[CC BY 4.0 for documentation](../kochen-specker-s3-6/LICENSE-DOCS.md).
