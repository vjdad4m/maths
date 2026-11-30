import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certLocal0_2_1 : localTail 63 119 125 := by decide +kernel
theorem certLocal0_2_2 : localTail 63 119 126 := by decide +kernel
theorem certLocal0_2_3 : localTail 63 119 159 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
