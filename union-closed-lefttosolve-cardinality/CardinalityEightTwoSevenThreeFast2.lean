import CardinalityEightTwoSevenThreeFast

namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified_fast_2 : ∀ a ∈ sixMasks, 111 ≤ a → a < 119 →
    ∀ b ∈ sixMasks, a < b → fastHigh a b = true →
    ∀ c ∈ sixMasks, b < c → fastHigh a c = true → fastHigh b c = true → fastProfile a b c := by
  decide +kernel
#print axioms verified_fast_2
end UnionClosedBoundary.EightTwoSeven
