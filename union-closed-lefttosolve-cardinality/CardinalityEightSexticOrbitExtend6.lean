import CardinalityEightSexticOrbitExtend6Part0
import CardinalityEightSexticOrbitExtend6Part1
import CardinalityEightSexticOrbitExtend6Part2
import CardinalityEightSexticOrbitExtend6Part3
import CardinalityEightSexticOrbitExtend6Part4
import CardinalityEightSexticOrbitExtend6Part5
import CardinalityEightSexticOrbitExtend6Part6

namespace UnionClosedBoundary.SexticOrbits
open Finset TwoSexticQuartics

theorem allExtend6 (i a : ℕ) (hi : i ∈ indices 6) (ha : a ∈ sextics)
    (hout : a ∉ profile 6 i) : extensionCert 6 i a := by
  change i ∈ List.range 56 at hi
  have hm := List.mem_range.mp hi
  by_cases h0 : i < 8
  · exact step6_0 i (List.mem_range.mpr h0) (by omega) a ha hout
  by_cases h1 : i < 16
  · exact step6_1 i (List.mem_range.mpr h1) (by omega) a ha hout
  by_cases h2 : i < 24
  · exact step6_2 i (List.mem_range.mpr h2) (by omega) a ha hout
  by_cases h3 : i < 32
  · exact step6_3 i (List.mem_range.mpr h3) (by omega) a ha hout
  by_cases h4 : i < 40
  · exact step6_4 i (List.mem_range.mpr h4) (by omega) a ha hout
  by_cases h5 : i < 48
  · exact step6_5 i (List.mem_range.mpr h5) (by omega) a ha hout
  exact step6_6 i (List.mem_range.mpr hm) (by omega) a ha hout

end UnionClosedBoundary.SexticOrbits
