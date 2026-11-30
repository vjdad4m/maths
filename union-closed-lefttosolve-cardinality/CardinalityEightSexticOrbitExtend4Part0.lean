import CardinalityEightSexticOrbitData

namespace UnionClosedBoundary.SexticOrbits
open Finset TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_0 :
    ∀ i ∈ List.range 8, 0 ≤ i → ∀ a ∈ sextics, a ∉ profile 4 i → extensionCert 4 i a := by
  decide +kernel
end UnionClosedBoundary.SexticOrbits
