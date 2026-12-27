# Common homology decks for finite families

[CommonFamily.lean](CommonFamily.lean) proves the finite-list and simultaneous theorems of [Hexagon 2612.09051v1](https://hexagonmath.org/2612.09051v1). Together with [FullCyclic](../long/FullCyclic.lean) and [CyclicDeck](../universal/CyclicDeck.lean), these cover all three main statements. Run `bash verification/multi.sh` from the repository root.

## Statements in OB.Rim.Joint

- `finite_family` and `rational_family` realize every finite family of finite abelian groups on a common vertex set for every sufficiently large size. The latter spells out rational acyclicity.
- `quantitative` uses the paper's bound, including the minimum of the two overheads. It follows from `simultaneous`, which works for all positive lengths and **n ≥ 1 + 5s + 9B**, with s factors and B total bits. The choices include order one. `layout` constructs the actual set of oriented faces for each choice.
- `on_deck` and `hidden` give the fixed-order applications. In particular, when t ≥ 1 and n ≥ 36t² + 37t + 1, a common deck hides 2^t distinct groups of order 2^(4t²) with the same first t kernel sizes.

The proofs use integral simplicial chains of complete-graph 2-complexes. [Realizes](../companions/homology-deck/Assembly.lean) includes the vertex count, the groups on the full set, torsion-freeness on proper subsets and the size-preserving deck bijections. The earlier optional geometric hypotheses VPlan and UPlan are absent from these statements.

## Construction and checks

Each word receives a center and a hub. The other vertices are a root, eight vertices per digit, a pair per word, one separator per digit or word, and any surplus separators. This gives the bound above. On each list a digit uses six public vertices consecutively. Two possible orders of the same six positions produce the local bit or cancel the two foreign readings. No separator is needed inside that block.

For word j, the list goes from its first separator to its hub. A chain of triangles through this hub visits every center starting with center j. Its last spoke is fixed by a root triangle. A separate two-vertex segment with a triangle through each hub makes that hub visible in every list. The pairing of endpoints is Latin. The [edge check](JointEdges.lean) verifies uniqueness and the [trace](JointTrace.lean) sums both kinds of paths. These choices replace the two auxiliary arrangements of the paper.

[MultiSeal](MultiSeal.lean) cuts one column per word. [JointForce](JointForce.lean) proves integral invertibility by solving against arbitrary abelian groups. [JointValue](JointValue.lean) proves the diagonal response to closing the columns. [JointProbe](JointProbe.lean) and [JointTest](JointTest.lean) witness a signed unit for each vertex and each word with zero response on all other words. [JointDeck](JointDeck.lean) verifies the conditional private-pair interchange on each proper subset, including the unused chords.
