import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certLocal1_0_2 : localTail 95 111 125 := by decide +kernel
theorem certLocal1_0_3 : localTail 95 111 126 := by decide +kernel
theorem certLocal1_0_4 : localTail 95 111 159 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
