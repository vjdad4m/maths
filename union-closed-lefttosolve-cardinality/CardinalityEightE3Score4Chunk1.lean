import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail4_3 : certificateTail 123 175 := by decide +kernel
theorem certTail4_4 : certificateTail 123 183 := by decide +kernel
theorem certTail4_5 : certificateTail 123 189 := by decide +kernel
theorem certTail4_6 : certificateTail 123 190 := by decide +kernel
theorem certTail4_7 : certificateTail 123 207 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
