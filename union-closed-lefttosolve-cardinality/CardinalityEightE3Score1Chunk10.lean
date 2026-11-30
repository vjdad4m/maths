import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certLocal1_5_7 : localTail 95 159 219 := by decide +kernel
theorem certLocal1_5_8 : localTail 95 159 221 := by decide +kernel
theorem certLocal1_5_9 : localTail 95 159 222 := by decide +kernel
theorem certTail1_6 : certificateTail 95 175 := by decide +kernel
theorem certTail1_7 : certificateTail 95 183 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
