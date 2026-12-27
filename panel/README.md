# Reading selected columns of an integral inverse

This part of the fixed-size proof for Hexagon 2612.08098v1 concerns actual rooted complexes and arbitrary integer matrices. Run `bash verification/panel.sh`.

[Response](Response.lean) uses a square block of signed face incidences with an integral inverse. A set of marked columns is removed permanently. Adding a root cone at a marked row then imposes the corresponding row of the sampled inverse, up to signs. [Marking](Marking.lean) proves this by lifting arbitrary abelian group assignments. [Reading](Reading.lean) computes integral homology for every selection and proves the rational tree condition for square selections of finite cokernel. [ReverseBoard](ReverseBoard.lean) complements the actual faces and exchanges the two sets of marks. The sampled matrix is transposed with the sign changes absorbed at the marks.

[IntegralTest](IntegralTest.lean) constructs the required inverse from triviality of every homogeneous solution over arbitrary abelian groups. The test needs injectivity only for the coordinates. Invertibility forces the faces indexing the other side to be distinct too. Fitting a given program on a geometric track is a separate task.
