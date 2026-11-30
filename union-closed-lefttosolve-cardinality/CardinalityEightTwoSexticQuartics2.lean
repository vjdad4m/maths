import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified123 : ∀ e ∈ sextics, 123 < e → qcap 123 e := by decide +kernel
theorem verified125 : ∀ e ∈ sextics, 125 < e → qcap 125 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
