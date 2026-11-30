import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certLocal0_6_0 : localTail 63 159 175 := by decide +kernel
theorem certLocal0_6_1 : localTail 63 159 183 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
