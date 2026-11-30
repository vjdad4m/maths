import CardinalityEightSexticOrbitQuarticsData

namespace UnionClosedBoundary.SexticOrbits
set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
theorem qCheck7_9 : ∀ j ∈ List.range 100, 90 ≤ j → quarticAudit 7 j := by decide +kernel
end UnionClosedBoundary.SexticOrbits
