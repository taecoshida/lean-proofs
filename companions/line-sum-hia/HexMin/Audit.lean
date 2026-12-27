import HexMin.RatForm
open HexMin
#check @dmin_spec_paper
#print axioms dmin_spec_paper
#print axioms dmin_spec
#print axioms thmA_exists
#print axioms thmA_not_exists
#print axioms thmB_exists
#print axioms no_critical_le_two
#print axioms q3d3_ratio_le_two
#print axioms cover_check
#print axioms circ27_check
#print axioms step_good
#print axioms family
#print axioms Good.circuit
#print axioms isCircuit_iff_rat
example : dmin 3 = 4 ∧ dmin 4 = 3 ∧ dmin 5 = 3 ∧ dmin 100 = 3 := by decide
