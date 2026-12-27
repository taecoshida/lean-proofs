import Rescale

/-! Explicit certificates for every small-prime valuation.
Once the valuation reaches K the zero-shift certificate suffices.
For the finitely many intermediate valuations use approximate roots
near 0,...,10, then scale by a unit. -/
namespace PteEleven
open LargePrimes
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
theorem witness2_12 : Certificate 2 roots (2^12) 11
    ![336,33,146,3,228,69,230,7,472,41,154] ![8,7,8,5,7,6,7,5,8,7,8] := by decide +kernel

theorem witness2_13 : Certificate 2 roots (2^13) 11
    ![352,65,482,3,196,5,198,7,232,73,106] ![8,7,8,5,7,6,7,5,8,7,8] := by decide +kernel

theorem witness2_14 : Certificate 2 roots (2^14) 11
    ![448,129,194,3,132,5,134,7,200,137,458] ![8,7,8,5,7,6,7,5,8,7,8] := by decide +kernel

theorem witness2_15 : Certificate 2 roots (2^15) 11
    ![384,1,386,3,4,5,6,7,392,9,394] ![8,7,8,5,7,6,7,5,8,7,8] := by decide +kernel

theorem witness2_16 : Certificate 2 roots (2^16) 11
    ![256,1,258,3,4,5,6,7,264,9,266] ![8,7,8,5,7,6,7,5,8,7,8] := by decide +kernel

theorem witness2_17 : Certificate 2 roots (2^17) 11
    ![0,1,2,3,4,5,6,7,8,9,10] ![8,7,8,5,7,6,7,5,8,7,8] := by decide +kernel

theorem witness2_18 : Certificate 2 roots (2^18) 11
    ![0,1,2,3,4,5,6,7,8,9,10] ![8,7,8,5,7,6,7,5,8,7,8] := by decide +kernel

theorem good2 {c : ℤ} (h11 : (2:ℤ)^11 ∣ c) : GoodAt 2 19 c := by
  have hJ : 166819*11 = ((2:ℕ)^(19-1)*(2-1))*7+1 := by decide +kernel
  by_cases h12 : (2:ℤ)^12 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl certificate_two (by decide +kernel) h11 h12
  by_cases h13 : (2:ℤ)^13 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl witness2_12 (by decide +kernel) h12 h13
  by_cases h14 : (2:ℤ)^14 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl witness2_13 (by decide +kernel) h13 h14
  by_cases h15 : (2:ℤ)^15 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl witness2_14 (by decide +kernel) h14 h15
  by_cases h16 : (2:ℤ)^16 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl witness2_15 (by decide +kernel) h15 h16
  by_cases h17 : (2:ℤ)^17 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl witness2_16 (by decide +kernel) h16 h17
  by_cases h18 : (2:ℤ)^18 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl witness2_17 (by decide +kernel) h17 h18
  by_cases h19 : (2:ℤ)^19 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl witness2_18 (by decide +kernel) h18 h19
  have hc : Certificate 2 roots 0 11 centers ![8,7,8,5,7,6,7,5,8,7,8] := by decide +kernel
  exact of_cert rfl hc (by decide +kernel) (Int.modEq_zero_iff_dvd.mpr (by simpa using h19)).symm

theorem witness3_7 : Certificate 3 roots (3^7) 11
    ![189,217,2,3,4,5,6,7,8,63,37] ![4,4,2,3,3,2,3,3,2,4,4] := by decide +kernel

theorem witness3_8 : Certificate 3 roots (3^8) 11
    ![81,163,2,3,4,5,6,7,8,171,91] ![4,4,2,3,3,2,3,3,2,4,4] := by decide +kernel

theorem good3 {c : ℤ} (h6 : (3:ℤ)^6 ∣ c) : GoodAt 3 9 c := by
  have hJ : 1193*11 = ((3:ℕ)^(9-1)*(3-1))*1+1 := by decide +kernel
  by_cases h7 : (3:ℤ)^7 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl certificate_three (by decide +kernel) h6 h7
  by_cases h8 : (3:ℤ)^8 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl witness3_7 (by decide +kernel) h7 h8
  by_cases h9 : (3:ℤ)^9 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl witness3_8 (by decide +kernel) h8 h9
  have hc : Certificate 3 roots 0 11 centers ![4,4,2,3,3,2,3,3,2,4,4] := by decide +kernel
  exact of_cert rfl hc (by decide +kernel) (Int.modEq_zero_iff_dvd.mpr (by simpa using h9)).symm

theorem witness5_4 : Certificate 5 roots (5^4) 11
    ![75,1,2,3,4,105,6,7,8,9,85] ![2,1,1,1,1,2,1,1,1,1,2] := by decide +kernel

theorem witness5_5 : Certificate 5 roots (5^5) 11
    ![0,1,2,3,4,5,6,7,8,9,10] ![2,1,1,1,1,2,1,1,1,1,2] := by decide +kernel

theorem witness5_6 : Certificate 5 roots (5^6) 11
    ![0,1,2,3,4,5,6,7,8,9,10] ![2,1,1,1,1,2,1,1,1,1,2] := by decide +kernel

theorem good5 {c : ℤ} (h3 : (5:ℤ)^3 ∣ c) : GoodAt 5 7 c := by
  have hJ : 34091*11 = ((5:ℕ)^(7-1)*(5-1))*6+1 := by decide +kernel
  by_cases h4 : (5:ℤ)^4 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl certificate_five (by decide +kernel) h3 h4
  by_cases h5 : (5:ℤ)^5 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl witness5_4 (by decide +kernel) h4 h5
  by_cases h6 : (5:ℤ)^6 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl witness5_5 (by decide +kernel) h5 h6
  by_cases h7 : (5:ℤ)^7 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl witness5_6 (by decide +kernel) h6 h7
  have hc : Certificate 5 roots 0 11 centers ![2,1,1,1,1,2,1,1,1,1,2] := by decide +kernel
  exact of_cert rfl hc (by decide +kernel) (Int.modEq_zero_iff_dvd.mpr (by simpa using h7)).symm

theorem good7 {c : ℤ} (h2 : (7:ℤ)^2 ∣ c) : GoodAt 7 3 c := by
  have hJ : 107*11 = ((7:ℕ)^(3-1)*(7-1))*4+1 := by decide +kernel
  by_cases h3 : (7:ℤ)^3 ∣ c
  case neg => exact scale_unit (by decide) hJ rfl certificate_seven (by decide +kernel) h2 h3
  have hc : Certificate 7 roots 0 11 centers ![1,1,1,1,0,0,0,1,1,1,1] := by decide +kernel
  exact of_cert rfl hc (by decide +kernel) (Int.modEq_zero_iff_dvd.mpr (by simpa using h3)).symm

end PteEleven
#print axioms PteEleven.good2
#print axioms PteEleven.good3
#print axioms PteEleven.good5
#print axioms PteEleven.good7
