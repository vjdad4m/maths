import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail10_0 : certificateTail 187 189 := by decide +kernel
theorem certTail10_1 : certificateTail 187 190 := by decide +kernel
theorem certTail10_2 : certificateTail 187 207 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
