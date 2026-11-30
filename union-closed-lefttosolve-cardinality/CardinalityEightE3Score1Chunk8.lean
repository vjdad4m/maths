import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certLocal1_5_0 : localTail 95 159 175 := by decide +kernel
theorem certLocal1_5_1 : localTail 95 159 183 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
