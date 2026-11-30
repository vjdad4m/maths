import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail2_0 : certificateTail 111 119 := by decide +kernel
theorem certTail2_1 : certificateTail 111 123 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
