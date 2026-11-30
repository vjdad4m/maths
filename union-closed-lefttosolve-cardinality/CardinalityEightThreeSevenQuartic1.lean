import CardinalityEightThreeSevenQuarticCore

namespace UnionClosedBoundary.EightThreeSeven
open Finset EightOneSeven EightTwoSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rooted_1 : ∀ s ∈ sixMasks, 123 ≤ s → s < 175 →
    ∀ a ∈ board3 s, pairCapacity (good3 s) 256 (around s a) ≤ 19 := by decide +kernel
#print axioms rooted_1
end UnionClosedBoundary.EightThreeSeven
