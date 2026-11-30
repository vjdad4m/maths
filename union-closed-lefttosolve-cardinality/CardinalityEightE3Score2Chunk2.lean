import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail2_5 : certificateTail 111 183 := by decide +kernel
theorem certTail2_6 : certificateTail 111 187 := by decide +kernel
theorem certTail2_7 : certificateTail 111 189 := by decide +kernel
theorem certTail2_8 : certificateTail 111 190 := by decide +kernel
theorem certTail2_9 : certificateTail 111 215 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
