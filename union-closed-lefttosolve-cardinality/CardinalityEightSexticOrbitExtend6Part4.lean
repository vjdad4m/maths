import CardinalityEightSexticOrbitData

namespace UnionClosedBoundary.SexticOrbits
open Finset TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step6_4 :
    ∀ i ∈ List.range 40, 32 ≤ i → ∀ a ∈ sextics, a ∉ profile 6 i → extensionCert 6 i a := by
  decide +kernel
end UnionClosedBoundary.SexticOrbits
