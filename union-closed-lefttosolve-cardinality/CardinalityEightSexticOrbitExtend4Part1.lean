import CardinalityEightSexticOrbitData

namespace UnionClosedBoundary.SexticOrbits
open Finset TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_1 :
    ∀ i ∈ List.range 11, 8 ≤ i → ∀ a ∈ sextics, a ∉ profile 4 i → extensionCert 4 i a := by
  decide +kernel
end UnionClosedBoundary.SexticOrbits
