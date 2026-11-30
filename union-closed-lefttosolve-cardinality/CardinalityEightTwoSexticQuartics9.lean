import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified231 : ∀ e ∈ sextics, 231 < e → qcap 231 e := by decide +kernel
theorem verified235 : ∀ e ∈ sextics, 235 < e → qcap 235 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
