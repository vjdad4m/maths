import CardinalityOrbitSortedCheck
import CardinalityElevenFiveTree33Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveTree33Wires7_0, orbitChoiceSorted fiveTree33Shape fiveTree33Fix7 25 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveTree33Wires7_0, orbitChoiceValid fiveTree33Shape fiveTree33Fix7 25 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveTree33OrbitOK7 : ∀ q ∈ fiveTree33Wires7, orbitChoiceValid fiveTree33Shape fiveTree33Fix7 25 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
