import CardinalityEightTwoSevenThreeFast

namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified_fast_4 : ∀ a ∈ sixMasks, 123 ≤ a → a < 125 →
    ∀ b ∈ sixMasks, a < b → fastHigh a b = true →
    ∀ c ∈ sixMasks, b < c → fastHigh a c = true → fastHigh b c = true → fastProfile a b c := by
  decide +kernel
#print axioms verified_fast_4
end UnionClosedBoundary.EightTwoSeven
