import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizePairFour4_125 :
    ∀ c ∈ sextics, 125 < c → ∀ d ∈ sextics, c < d → cert4 123 125 c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
