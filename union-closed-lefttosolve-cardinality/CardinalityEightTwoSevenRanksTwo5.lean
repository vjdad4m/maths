import CardinalityEightTwoSevenRanksCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem v2_5 : ∀ a ∈ sixMasks, 237 ≤ a → a < 246 → ∀ b ∈ sixMasks, a < b →
    sexticPairValid {a,b} → searchClique (good {a,b}) 256 19 (board {a,b} 4) = false := by decide +kernel
#print axioms v2_5
end UnionClosedBoundary.EightTwoSeven
