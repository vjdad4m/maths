import CardinalityEightTwoSevenDenseCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem qtwo_3 : ∀ a ∈ sixMasks, 190 ≤ a → a < 221 → ∀ b ∈ sixMasks,
     a < b → sexticPairValid {a,b} → profileCheck {a,b} := by
   unfold profileCheck
   decide +kernel
#print axioms qtwo_3
end UnionClosedBoundary.EightTwoSeven
