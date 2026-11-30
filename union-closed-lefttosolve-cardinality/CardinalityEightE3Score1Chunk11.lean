import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail1_8 : certificateTail 95 187 := by decide +kernel
theorem certTail1_9 : certificateTail 95 189 := by decide +kernel
theorem certTail1_10 : certificateTail 95 190 := by decide +kernel
theorem certTail1_11 : certificateTail 95 207 := by decide +kernel
theorem certTail1_12 : certificateTail 95 215 := by decide +kernel
theorem certTail1_13 : certificateTail 95 219 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
