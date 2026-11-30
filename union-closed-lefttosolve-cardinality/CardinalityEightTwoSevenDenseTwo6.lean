import CardinalityEightTwoSevenDenseCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem qtwo_6 : ∀ a ∈ sixMasks, 246 ≤ a → a < 256 → ∀ b ∈ sixMasks,
     a < b → sexticPairValid {a,b} → profileCheck {a,b} := by
   unfold profileCheck
   decide +kernel
#print axioms qtwo_6
end UnionClosedBoundary.EightTwoSeven
