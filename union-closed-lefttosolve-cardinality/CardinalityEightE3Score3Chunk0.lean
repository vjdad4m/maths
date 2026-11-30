import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail3_0 : certificateTail 119 123 := by decide +kernel
theorem certTail3_1 : certificateTail 119 125 := by decide +kernel
theorem certTail3_2 : certificateTail 119 126 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
