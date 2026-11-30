import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree6Wires3_0, orbitChoiceValid fiveTree6Shape fiveTree6Fix3 896 q := by decide +kernel

theorem fiveTree6OrbitOK3 : ∀ q ∈ fiveTree6Wires3, orbitChoiceValid fiveTree6Shape fiveTree6Fix3 896 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
