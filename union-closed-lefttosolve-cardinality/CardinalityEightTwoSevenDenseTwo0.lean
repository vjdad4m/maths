import CardinalityEightTwoSevenDenseCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem qtwo_0 : ∀ a ∈ sixMasks, 63 ≤ a → a < 123 → ∀ b ∈ sixMasks,
     a < b → sexticPairValid {a,b} → profileCheck {a,b} := by
   unfold profileCheck
   decide +kernel
#print axioms qtwo_0
end UnionClosedBoundary.EightTwoSeven
