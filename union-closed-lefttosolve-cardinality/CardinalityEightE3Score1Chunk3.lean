import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certLocal1_1_1 : localTail 95 119 125 := by decide +kernel
theorem certLocal1_1_2 : localTail 95 119 126 := by decide +kernel
theorem certLocal1_1_3 : localTail 95 119 159 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
