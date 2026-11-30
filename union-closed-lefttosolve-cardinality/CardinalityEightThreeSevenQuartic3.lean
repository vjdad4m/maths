import CardinalityEightThreeSevenQuarticCore

namespace UnionClosedBoundary.EightThreeSeven
open Finset EightOneSeven EightTwoSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rooted_3 : ∀ s ∈ sixMasks, 190 ≤ s → s < 221 →
    ∀ a ∈ board3 s, pairCapacity (good3 s) 256 (around s a) ≤ 19 := by decide +kernel
#print axioms rooted_3
end UnionClosedBoundary.EightThreeSeven
