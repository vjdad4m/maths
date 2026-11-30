import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail4_0 : certificateTail 123 125 := by decide +kernel
theorem certTail4_1 : certificateTail 123 126 := by decide +kernel
theorem certTail4_2 : certificateTail 123 159 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
