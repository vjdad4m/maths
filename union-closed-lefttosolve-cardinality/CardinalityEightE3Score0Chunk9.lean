import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certLocal0_1_2 : localTail 63 111 125 := by decide +kernel
theorem certLocal0_1_3 : localTail 63 111 126 := by decide +kernel
theorem certLocal0_1_4 : localTail 63 111 159 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
