import CardinalityEightTwoSevenDenseCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem out_0 : ∀ s ∈ sixMasks, 63 ≤ s → s < 123 → ∀ a ∈ board {s} 4,
     a ||| s ≠ s → outsideCheck s a := by
   unfold outsideCheck
   decide +kernel
#print axioms out_0
end UnionClosedBoundary.EightTwoSeven
