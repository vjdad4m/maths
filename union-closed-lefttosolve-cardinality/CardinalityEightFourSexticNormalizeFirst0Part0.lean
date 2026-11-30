import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizePairFour0_0 :
    ∀ c ∈ sextics, 95 < c → ∀ d ∈ sextics, c < d → cert4 63 95 c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
