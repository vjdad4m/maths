import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizePairFour4_246 :
    ∀ c ∈ sextics, 246 < c → ∀ d ∈ sextics, c < d → cert4 123 246 c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
