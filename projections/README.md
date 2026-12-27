# Kochen–Specker coloring of projections

[ProjectionKS](ProjectionKS.lean) proves Remark 8.7 of 2612.08086v1.
The statement `KSProbe.Proj.projection_explicit` uses 3 × 3 matrices over
the subring ℤ[1/6] and a map to Fin 2. For any finite family of pairwise
orthogonal symmetric idempotents, the values sum to the value on the sum.
At most one member is white, and exactly one is white if their sum is the identity.

[Reflection](Reflection.lean) uses a cubic identity for the determinant of
I ± A. A nonzero proper projection has trace one or two. In the trace-one
case twice the projection minus the identity is a half turn in Γ.
[Atoms](Atoms.lean) applies the group coloring rule to orthogonal trace-one
projections. [Valuation](Valuation.lean) handles complements and finite sums.
[MatrixColoring](MatrixColoring.lean) transfers the argument to matrices
over the subring. The final step uses the original `KSProbe.isKS_Gam`.

This argument makes no assertion about hidden states on arbitrary commuting
symmetric matrices. It does not establish the comparison with the Bruhat–Tits
tree or a proof without choice. The original project is kept unchanged.
Run `bash verification/projections.sh` at the repository root.
