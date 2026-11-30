import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certLocal0_6_7 : localTail 63 159 219 := by decide +kernel
theorem certLocal0_6_8 : localTail 63 159 221 := by decide +kernel
theorem certLocal0_6_9 : localTail 63 159 222 := by decide +kernel
theorem certTail0_7 : certificateTail 63 175 := by decide +kernel
theorem certTail0_8 : certificateTail 63 183 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
