import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certLocal1_5_2 : localTail 95 159 187 := by decide +kernel
theorem certLocal1_5_3 : localTail 95 159 189 := by decide +kernel
theorem certLocal1_5_4 : localTail 95 159 190 := by decide +kernel
theorem certLocal1_5_5 : localTail 95 159 207 := by decide +kernel
theorem certLocal1_5_6 : localTail 95 159 215 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
