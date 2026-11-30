import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail5_0 : certificateTail 125 126 := by decide +kernel
theorem certTail5_1 : certificateTail 125 159 := by decide +kernel
theorem certTail5_2 : certificateTail 125 175 := by decide +kernel
theorem certTail5_3 : certificateTail 125 183 := by decide +kernel
theorem certTail5_4 : certificateTail 125 187 := by decide +kernel
theorem certTail5_5 : certificateTail 125 190 := by decide +kernel
theorem certTail5_6 : certificateTail 125 207 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
