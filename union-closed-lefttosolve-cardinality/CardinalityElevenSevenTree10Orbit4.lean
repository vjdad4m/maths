import CardinalityElevenSevenTree10Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree10Wires4_0, orbitChoiceSorted sevenTree10Shape sevenTree10Fix4 704 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree10Wires4_0, orbitChoiceValid sevenTree10Shape sevenTree10Fix4 704 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree10OrbitOK4 : ∀ q ∈ sevenTree10Wires4, orbitChoiceValid sevenTree10Shape sevenTree10Fix4 704 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
