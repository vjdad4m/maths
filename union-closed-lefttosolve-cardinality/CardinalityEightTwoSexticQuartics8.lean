import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified221 : ∀ e ∈ sextics, 221 < e → qcap 221 e := by decide +kernel
theorem verified222 : ∀ e ∈ sextics, 222 < e → qcap 222 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
