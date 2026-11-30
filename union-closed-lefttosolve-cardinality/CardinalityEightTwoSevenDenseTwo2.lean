import CardinalityEightTwoSevenDenseCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem qtwo_2 : ∀ a ∈ sixMasks, 175 ≤ a → a < 190 → ∀ b ∈ sixMasks,
     a < b → sexticPairValid {a,b} → profileCheck {a,b} := by
   unfold profileCheck
   decide +kernel
#print axioms qtwo_2
end UnionClosedBoundary.EightTwoSeven
