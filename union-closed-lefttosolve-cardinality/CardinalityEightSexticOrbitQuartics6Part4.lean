import CardinalityEightSexticOrbitQuarticsData

namespace UnionClosedBoundary.SexticOrbits
set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
theorem qCheck6_4 : ∀ j ∈ List.range 50, 40 ≤ j → quarticAudit 6 j := by decide +kernel
end UnionClosedBoundary.SexticOrbits
