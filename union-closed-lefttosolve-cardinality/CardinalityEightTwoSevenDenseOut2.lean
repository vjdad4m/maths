import CardinalityEightTwoSevenDenseCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem out_2 : ∀ s ∈ sixMasks, 175 ≤ s → s < 190 → ∀ a ∈ board {s} 4,
     a ||| s ≠ s → outsideCheck s a := by
   unfold outsideCheck
   decide +kernel
#print axioms out_2
end UnionClosedBoundary.EightTwoSeven
