import CardinalityEightThreeSevenQuarticCore

namespace UnionClosedBoundary.EightThreeSeven
open Finset EightOneSeven EightTwoSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rooted_out_0 : ∀ s ∈ sixMasks, 63 ≤ s → s < 123 →
    ∀ a ∈ board3 s, a ||| s ≠ s → pairCapacity (good3 s) 256 (around s a) ≤ 14 := by decide +kernel
#print axioms rooted_out_0
end UnionClosedBoundary.EightThreeSeven
