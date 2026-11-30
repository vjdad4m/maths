import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certLocal1_0_0 : localTail 95 111 119 := by decide +kernel
theorem certLocal1_0_1 : localTail 95 111 123 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
