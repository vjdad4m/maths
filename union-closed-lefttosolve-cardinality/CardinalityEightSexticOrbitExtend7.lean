import CardinalityEightSexticOrbitExtend7Part0
import CardinalityEightSexticOrbitExtend7Part1
import CardinalityEightSexticOrbitExtend7Part2
import CardinalityEightSexticOrbitExtend7Part3
import CardinalityEightSexticOrbitExtend7Part4
import CardinalityEightSexticOrbitExtend7Part5
import CardinalityEightSexticOrbitExtend7Part6
import CardinalityEightSexticOrbitExtend7Part7
import CardinalityEightSexticOrbitExtend7Part8
import CardinalityEightSexticOrbitExtend7Part9
import CardinalityEightSexticOrbitExtend7Part10
import CardinalityEightSexticOrbitExtend7Part11
import CardinalityEightSexticOrbitExtend7Part12
import CardinalityEightSexticOrbitExtend7Part13
import CardinalityEightSexticOrbitExtend7Part14

namespace UnionClosedBoundary.SexticOrbits
open Finset TwoSexticQuartics

theorem allExtend7 (i a : ℕ) (hi : i ∈ indices 7) (ha : a ∈ sextics)
    (hout : a ∉ profile 7 i) : extensionCert 7 i a := by
  change i ∈ List.range 115 at hi
  have hm := List.mem_range.mp hi
  by_cases h0 : i < 8
  · exact step7_0 i (List.mem_range.mpr h0) (by omega) a ha hout
  by_cases h1 : i < 16
  · exact step7_1 i (List.mem_range.mpr h1) (by omega) a ha hout
  by_cases h2 : i < 24
  · exact step7_2 i (List.mem_range.mpr h2) (by omega) a ha hout
  by_cases h3 : i < 32
  · exact step7_3 i (List.mem_range.mpr h3) (by omega) a ha hout
  by_cases h4 : i < 40
  · exact step7_4 i (List.mem_range.mpr h4) (by omega) a ha hout
  by_cases h5 : i < 48
  · exact step7_5 i (List.mem_range.mpr h5) (by omega) a ha hout
  by_cases h6 : i < 56
  · exact step7_6 i (List.mem_range.mpr h6) (by omega) a ha hout
  by_cases h7 : i < 64
  · exact step7_7 i (List.mem_range.mpr h7) (by omega) a ha hout
  by_cases h8 : i < 72
  · exact step7_8 i (List.mem_range.mpr h8) (by omega) a ha hout
  by_cases h9 : i < 80
  · exact step7_9 i (List.mem_range.mpr h9) (by omega) a ha hout
  by_cases h10 : i < 88
  · exact step7_10 i (List.mem_range.mpr h10) (by omega) a ha hout
  by_cases h11 : i < 96
  · exact step7_11 i (List.mem_range.mpr h11) (by omega) a ha hout
  by_cases h12 : i < 104
  · exact step7_12 i (List.mem_range.mpr h12) (by omega) a ha hout
  by_cases h13 : i < 112
  · exact step7_13 i (List.mem_range.mpr h13) (by omega) a ha hout
  exact step7_14 i (List.mem_range.mpr hm) (by omega) a ha hout

end UnionClosedBoundary.SexticOrbits
