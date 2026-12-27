# Local minima for ideal pairs of size eleven

[2612.03780v1](https://hexagonmath.org/2612.03780v1). Run `bash verification/obstructions.sh` from the repository root. The original four minima are imported from [Solution](../pte-eleven/Solution.lean), and the four remaining attainment witnesses from [LargePrimeWitnesses](../local-minima/LargePrimeWitnesses.lean).

[AllPrimes](AllPrimes.lean) proves the main theorem for multisets, with repetitions allowed. `eight_minima` gives the least valuations 11, 6, 3, 2, 1, 1, 1, 1 at the primes 2 through 19 in increasing order. `full_divisor` proves divisibility of the nonzero integer constant by 422378820864000. `local_necessity` even allows unrelated local pairs. This establishes the necessary direction of the prescribed-constant criterion. It does not assert existence of an ideal pair over the integers.

## Proof details

* [PowerTrace](PowerTrace.lean) uses the numerator of a weighted logarithmic derivative to prove the power-sum relations without division.
* [Residues](Residues.lean) expresses signed root multiplicities as a polynomial of degree p−12 with nonzero leading coefficient when the difference is a unit and p exceeds eleven. [Center](Center.lean) normalizes the leading term and cancels the next term by an affine change of input.
* [Opposites](Opposites.lean), [WeightCheck](WeightCheck.lean) and [ProfileTests](ProfileTests.lean) justify splitting the test into even and odd parts. At 19 the two outer enumerations each have 19³ coefficient tuples. Candidates passing the parity bounds face a final test of the original weight. The [finite calculations](ShortTables.lean) use kernel reduction.
* At 11 both multisets reduce to single, distinct residue classes. [Eleven](Eleven.lean) evaluates a cubic with zero derivative at both representatives, yielding a contradiction modulo 121.
