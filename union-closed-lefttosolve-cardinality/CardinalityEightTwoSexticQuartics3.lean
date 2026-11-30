import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified126 : ∀ e ∈ sextics, 126 < e → qcap 126 e := by decide +kernel
theorem verified159 : ∀ e ∈ sextics, 159 < e → qcap 159 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
