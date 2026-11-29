import CardinalityEightTwoSevenRanksCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem v2_6 : ∀ a ∈ sixMasks, 246 ≤ a → a < 256 → ∀ b ∈ sixMasks, a < b →
    sexticPairValid {a,b} → searchClique (good {a,b}) 256 19 (board {a,b} 4) = false := by decide +kernel
#print axioms v2_6
end UnionClosedBoundary.EightTwoSeven
