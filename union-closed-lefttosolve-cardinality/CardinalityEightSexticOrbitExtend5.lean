import CardinalityEightSexticOrbitExtend5Part0
import CardinalityEightSexticOrbitExtend5Part1
import CardinalityEightSexticOrbitExtend5Part2

namespace UnionClosedBoundary.SexticOrbits
open Finset TwoSexticQuartics

theorem allExtend5 (i a : ℕ) (hi : i ∈ indices 5) (ha : a ∈ sextics)
    (hout : a ∉ profile 5 i) : extensionCert 5 i a := by
  change i ∈ List.range 24 at hi
  have hm := List.mem_range.mp hi
  by_cases h0 : i < 8
  · exact step5_0 i (List.mem_range.mpr h0) (by omega) a ha hout
  by_cases h1 : i < 16
  · exact step5_1 i (List.mem_range.mpr h1) (by omega) a ha hout
  exact step5_2 i (List.mem_range.mpr hm) (by omega) a ha hout

end UnionClosedBoundary.SexticOrbits
