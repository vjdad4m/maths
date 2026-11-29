import CardinalityEightTwoSevenRanksCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem v2_4 : ∀ a ∈ sixMasks, 221 ≤ a → a < 237 → ∀ b ∈ sixMasks, a < b →
    sexticPairValid {a,b} → searchClique (good {a,b}) 256 19 (board {a,b} 4) = false := by decide +kernel
#print axioms v2_4
end UnionClosedBoundary.EightTwoSeven
