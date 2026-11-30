import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified187 : ∀ e ∈ sextics, 187 < e → qcap 187 e := by decide +kernel
theorem verified189 : ∀ e ∈ sextics, 189 < e → qcap 189 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
