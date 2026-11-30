import CardinalityEightThreeSevenLargeScoreCore

namespace UnionClosedBoundary.EightThreeSevenScore
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem certTail1_3 : certificateTail 95 125 := by decide +kernel

end UnionClosedBoundary.EightThreeSevenScore
