import CardinalityElevenSevenTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree6Wires16_0, orbitChoiceSorted sevenTree6Shape sevenTree6Fix16 25 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree6Wires16_0, orbitChoiceValid sevenTree6Shape sevenTree6Fix16 25 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sevenTree6Wires16_1, orbitChoiceSorted sevenTree6Shape sevenTree6Fix16 25 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sevenTree6Wires16_1, orbitChoiceValid sevenTree6Shape sevenTree6Fix16 25 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem sevenTree6OrbitOK16 : ∀ q ∈ sevenTree6Wires16, orbitChoiceValid sevenTree6Shape sevenTree6Fix16 25 q := by
  intro q h
  simp only [sevenTree6Wires16, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
