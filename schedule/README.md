# Prescribed capacity for simultaneous face exchange

Hexagon [2612.08098v1](https://hexagonmath.org/2612.08098v1). Run `bash verification/schedule.sh`. This discharges the geometric hypothesis `OnTracks` from [TrackReduction](../familycost/TrackReduction.lean).

## Statements

* [AllTracks](AllTracks.lean) proves `SingleSlot.Quantitative.tracks` for every finite index type with at least two members. For positive deficit, `fixed_entire` retains the actual decompositions of T and all targets, positive orders, the interlacing conditions and the simultaneous cokernel isomorphisms for every subset of faces. The face counts and common intersection follow from [Intersection](../simultaneous/Intersection.lean).
* [CompleteFamily](CompleteFamily.lean), in namespace `SingleSlot.Complete`, gives C1 under the binomial size condition (including zero deficit), the fixed-size minimum deficit and pair realization of C2, and **both** bounds of C3. The uniform estimate quantifies over the target groups *after* choosing the dimension threshold. The constant depends only on the cardinality of the index type and is positive by [ProgramSpace](../tracks/ProgramSpace.lean). The path lemma [subpaths](../simultaneous/BooleanPaths.lean) applies to every shortest walk.
* The group orders use base-two logarithms. The prescribed size condition is sufficient for the construction. The profile inequalities remain necessary without it.

## Construction

[Sections](Sections.lean) sequences instructions while keeping input and output times injective. [Primitives](Primitives.lean), [Multiples](Multiples.lean) and [Sweep](Sweep.lean) implement binary scaling, accumulation and iteration. [ArrayData](ArrayData.lean) gives a common matrix for two schedules. [ForwardProgram](ForwardProgram.lean) reads one basis input at a time, updating one accumulator per target. [ReverseProgram](ReverseProgram.lean) keeps those inputs and outputs one row at a time.

[FitMatrices](FitMatrices.lean) uses [actual simplex faces](../wire/) in the smaller dimension and takes the [signed complementary board](../panel/) if necessary. [FitColumns](FitColumns.lean) identifies the sampled inverse entries in the integral basis with the interlacing columns. [ScriptCost](ScriptCost.lean) bounds both instruction counts by the [integer budget](../program/TotalBudget.lean). The resulting complexes share a single injection of face labels, including when orders coincide.
