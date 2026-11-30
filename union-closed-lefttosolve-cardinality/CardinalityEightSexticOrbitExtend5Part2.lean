import CardinalityEightSexticOrbitData

namespace UnionClosedBoundary.SexticOrbits
open Finset TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step5_2 :
    ∀ i ∈ List.range 24, 16 ≤ i → ∀ a ∈ sextics, a ∉ profile 5 i → extensionCert 5 i a := by
  decide +kernel
end UnionClosedBoundary.SexticOrbits
