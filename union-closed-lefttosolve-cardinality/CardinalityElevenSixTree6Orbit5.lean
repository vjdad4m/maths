import CardinalityElevenSixTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree6Wires5_0, orbitChoiceSorted sixTree6Shape sixTree6Fix5 387 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree6Wires5_0, orbitChoiceValid sixTree6Shape sixTree6Fix5 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree6Wires5_1, orbitChoiceSorted sixTree6Shape sixTree6Fix5 387 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree6Wires5_1, orbitChoiceValid sixTree6Shape sixTree6Fix5 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sixTree6Wires5_2, orbitChoiceSorted sixTree6Shape sixTree6Fix5 387 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sixTree6Wires5_2, orbitChoiceValid sixTree6Shape sixTree6Fix5 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem sixTree6OrbitOK5 : ∀ q ∈ sixTree6Wires5, orbitChoiceValid sixTree6Shape sixTree6Fix5 387 q := by
  intro q h
  simp only [sixTree6Wires5, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
