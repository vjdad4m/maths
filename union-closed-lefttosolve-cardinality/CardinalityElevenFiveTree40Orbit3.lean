import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree40Wires3_0, orbitChoiceValid fiveTree40Shape fiveTree40Fix3 140 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree40Wires3_1, orbitChoiceValid fiveTree40Shape fiveTree40Fix3 140 q := by decide +kernel

theorem fiveTree40OrbitOK3 : ∀ q ∈ fiveTree40Wires3, orbitChoiceValid fiveTree40Shape fiveTree40Fix3 140 q := by
  intro q h
  simp only [fiveTree40Wires3, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
