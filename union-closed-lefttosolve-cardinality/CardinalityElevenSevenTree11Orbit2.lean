import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree11Wires2_0, orbitChoiceSorted sevenTree11Shape sevenTree11Fix2 515 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree11Wires2_0, orbitChoiceValid sevenTree11Shape sevenTree11Fix2 515 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sevenTree11Wires2_1, orbitChoiceSorted sevenTree11Shape sevenTree11Fix2 515 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sevenTree11Wires2_1, orbitChoiceValid sevenTree11Shape sevenTree11Fix2 515 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem sevenTree11OrbitOK2 : ∀ q ∈ sevenTree11Wires2, orbitChoiceValid sevenTree11Shape sevenTree11Fix2 515 q := by
  intro q h
  simp only [sevenTree11Wires2, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
