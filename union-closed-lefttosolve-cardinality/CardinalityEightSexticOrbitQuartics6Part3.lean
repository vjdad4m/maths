import CardinalityEightSexticOrbitQuarticsData

namespace UnionClosedBoundary.SexticOrbits
set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
theorem qCheck6_3 : ∀ j ∈ List.range 40, 30 ≤ j → quarticAudit 6 j := by decide +kernel
end UnionClosedBoundary.SexticOrbits
