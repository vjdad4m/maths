import CardinalityEightTwoSevenDenseCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem qtwo_4 : ∀ a ∈ sixMasks, 221 ≤ a → a < 237 → ∀ b ∈ sixMasks,
     a < b → sexticPairValid {a,b} → profileCheck {a,b} := by
   unfold profileCheck
   decide +kernel
#print axioms qtwo_4
end UnionClosedBoundary.EightTwoSeven
