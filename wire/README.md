# Programs on a separated track

Run `bash verification/wire.sh`. This proves the geometric part of the bounded-register construction in [2612.08098v1](https://hexagonmath.org/2612.08098v1).

Given a separated track with at least 13 columns in addition to the registers, [Film.fits](Fits.lean) implements a subtraction program as a block of actual signed simplicial incidences with an integral inverse. The marked submatrix of that inverse is the transfer matrix, up to independent input and output signs. It can be sampled directly or with [complementary faces](../panel/ReverseBoard.lean).

- [Gates](Gates.lean) uses two zero sources and three work columns. At a position the input pair for a register uses the incoming color, its output pair the outgoing color. A subtraction first produces the pair between sources, then copies it along three temporary pairs to the destination. Other registers pass through. This allows the destination to coincide with either register source.
- [Tape](Tape.lean) locates the active coordinates. [Handoff](Handoff.lean) checks both kinds of transition and rules out extra boundary terms. [LocalStep](LocalStep.lean) verifies the equations of the actual triangles.
- [Motion](Motion.lean) proves integral invertibility from homogeneous constraints over arbitrary abelian groups. [SourceSignal](SourceSignal.lean) proves that a marked input has unit response. [Replay](Replay.lean) tracks the sign of each unit input to every observation. [WireBoard](WireBoard.lean) identifies the inverse entries.

The input to this theorem includes the execution of a program of the specified length. Its compilation for the interlacing matrices is separate.
