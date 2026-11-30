import CardinalityElevenFiveTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree18Wires0_0, orbitChoiceValid fiveTree18Shape fiveTree18Fix0 35 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree18Wires0_1, orbitChoiceValid fiveTree18Shape fiveTree18Fix0 35 q := by decide +kernel

theorem fiveTree18OrbitOK0 : ∀ q ∈ fiveTree18Wires0, orbitChoiceValid fiveTree18Shape fiveTree18Fix0 35 q := by
  intro q h
  simp only [fiveTree18Wires0, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
