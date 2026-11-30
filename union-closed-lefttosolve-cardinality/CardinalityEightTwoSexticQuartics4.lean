import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified175 : ∀ e ∈ sextics, 175 < e → qcap 175 e := by decide +kernel
theorem verified183 : ∀ e ∈ sextics, 183 < e → qcap 183 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
