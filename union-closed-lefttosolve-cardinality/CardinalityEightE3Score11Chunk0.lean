import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail11_0 : certificateTail 189 190 := by decide +kernel
theorem certTail11_1 : certificateTail 189 207 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
