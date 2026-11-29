import CardinalityEightTwoSevenRanksCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem v2_1 : ∀ a ∈ sixMasks, 123 ≤ a → a < 175 → ∀ b ∈ sixMasks, a < b →
    sexticPairValid {a,b} → searchClique (good {a,b}) 256 19 (board {a,b} 4) = false := by decide +kernel
#print axioms v2_1
end UnionClosedBoundary.EightTwoSeven
