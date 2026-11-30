import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail2_2 : certificateTail 111 125 := by decide +kernel
theorem certTail2_3 : certificateTail 111 126 := by decide +kernel
theorem certTail2_4 : certificateTail 111 159 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
