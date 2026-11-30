import CardinalityEightSexticOrbitData

namespace UnionClosedBoundary.SexticOrbits
open Finset TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step7_10 :
    ∀ i ∈ List.range 88, 80 ≤ i → ∀ a ∈ sextics, a ∉ profile 7 i → extensionCert 7 i a := by
  decide +kernel
end UnionClosedBoundary.SexticOrbits
