import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizePairFour5_222 :
    ∀ c ∈ sextics, 222 < c → ∀ d ∈ sextics, c < d → cert4 125 222 c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
