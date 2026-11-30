import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail7_3 : certificateTail 159 189 := by decide +kernel
theorem certTail7_4 : certificateTail 159 190 := by decide +kernel
theorem certTail7_5 : certificateTail 159 207 := by decide +kernel
theorem certTail7_6 : certificateTail 159 215 := by decide +kernel
theorem certTail7_7 : certificateTail 159 219 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
