import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizePairFour5_221 :
    ∀ c ∈ sextics, 221 < c → ∀ d ∈ sextics, c < d → cert4 125 221 c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
