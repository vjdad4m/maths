import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail7_0 : certificateTail 159 175 := by decide +kernel
theorem certTail7_1 : certificateTail 159 183 := by decide +kernel
theorem certTail7_2 : certificateTail 159 187 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
