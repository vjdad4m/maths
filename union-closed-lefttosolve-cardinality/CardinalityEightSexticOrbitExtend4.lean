import CardinalityEightSexticOrbitExtend4Part0
import CardinalityEightSexticOrbitExtend4Part1

namespace UnionClosedBoundary.SexticOrbits
open Finset TwoSexticQuartics

theorem allExtend4 (i a : ℕ) (hi : i ∈ indices 4) (ha : a ∈ sextics)
    (hout : a ∉ profile 4 i) : extensionCert 4 i a := by
  change i ∈ List.range 11 at hi
  have hm := List.mem_range.mp hi
  by_cases h0 : i < 8
  · exact step4_0 i (List.mem_range.mpr h0) (by omega) a ha hout
  exact step4_1 i (List.mem_range.mpr hm) (by omega) a ha hout

end UnionClosedBoundary.SexticOrbits
