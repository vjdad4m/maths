import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail3_3 : certificateTail 119 159 := by decide +kernel
theorem certTail3_4 : certificateTail 119 175 := by decide +kernel
theorem certTail3_5 : certificateTail 119 187 := by decide +kernel
theorem certTail3_6 : certificateTail 119 189 := by decide +kernel
theorem certTail3_7 : certificateTail 119 190 := by decide +kernel
theorem certTail3_8 : certificateTail 119 207 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
