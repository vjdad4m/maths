import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail9_0 : certificateTail 183 187 := by decide +kernel
theorem certTail9_1 : certificateTail 183 189 := by decide +kernel
theorem certTail9_2 : certificateTail 183 190 := by decide +kernel
theorem certTail9_3 : certificateTail 183 207 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
