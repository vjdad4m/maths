import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizePairFour4_235 :
    ∀ c ∈ sextics, 235 < c → ∀ d ∈ sextics, c < d → cert4 123 235 c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
