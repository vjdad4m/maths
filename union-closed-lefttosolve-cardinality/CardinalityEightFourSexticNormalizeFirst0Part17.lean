import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizePairFour0_17 :
    ∀ c ∈ sextics, 231 < c → ∀ d ∈ sextics, c < d → cert4 63 231 c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
