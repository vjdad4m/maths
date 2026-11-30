import CardinalityEightThreeSevenQuarticCore

namespace UnionClosedBoundary.EightThreeSeven
open Finset EightOneSeven EightTwoSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rooted_out_2 : ∀ s ∈ sixMasks, 175 ≤ s → s < 190 →
    ∀ a ∈ board3 s, a ||| s ≠ s → pairCapacity (good3 s) 256 (around s a) ≤ 14 := by decide +kernel
#print axioms rooted_out_2
end UnionClosedBoundary.EightThreeSeven
