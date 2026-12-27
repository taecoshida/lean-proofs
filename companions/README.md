# Supplementary proof sources

By Tae Coshida with AI assistance. Lean 4.37.1. No human peer review or
priority claim. This directory separates conditional proofs from theorems
about the concrete geometric constructions. No project here imports
an admitted statement from a challenge template.

* [Line sums, Theorem 1A](https://hexagonmath.org/2612.05144v3).
  The author's HIA extension, original December 22 source snapshot.
  In line-sum-hia run `lake build` and `lake env lean HexMin/Audit.lean`.
  The target is HexMin.dmin_spec_paper, the least dimension. This is
  not a Lean proof of Theorems 1B and 1C.
* [One homology deck](https://hexagonmath.org/2612.09051v1).
  In homology-deck run `bash replay.sh` with the pinned Mathlib dependency
  paths on LEAN_PATH (see the public check workflow). This is an earlier
  development of ingredients, not a complete proof of the manuscript.
  OB.V and OB.exponential depend on geometric plans. Read the types in
  Verify.lean together with the axiom lists. Neither the general VPlan nor
  UPlan is supplied. Passing these checks does not discharge the assumptions.
