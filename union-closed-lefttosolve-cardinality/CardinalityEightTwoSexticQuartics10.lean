import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified237 : ∀ e ∈ sextics, 237 < e → qcap 237 e := by decide +kernel
theorem verified238 : ∀ e ∈ sextics, 238 < e → qcap 238 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
