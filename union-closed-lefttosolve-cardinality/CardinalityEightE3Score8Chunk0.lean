import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail8_0 : certificateTail 175 183 := by decide +kernel
theorem certTail8_1 : certificateTail 175 187 := by decide +kernel
theorem certTail8_2 : certificateTail 175 189 := by decide +kernel
theorem certTail8_3 : certificateTail 175 190 := by decide +kernel
theorem certTail8_4 : certificateTail 175 215 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
