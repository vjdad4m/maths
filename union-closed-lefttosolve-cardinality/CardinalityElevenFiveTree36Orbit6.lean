import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree36Wires6_0, orbitChoiceValid fiveTree36Shape fiveTree36Fix6 305 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree36Wires6_1, orbitChoiceValid fiveTree36Shape fiveTree36Fix6 305 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree36Wires6_2, orbitChoiceValid fiveTree36Shape fiveTree36Fix6 305 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveTree36Wires6_3, orbitChoiceValid fiveTree36Shape fiveTree36Fix6 305 q := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveTree36Wires6_4, orbitChoiceValid fiveTree36Shape fiveTree36Fix6 305 q := by decide +kernel
private theorem ok5 : ∀ q ∈ fiveTree36Wires6_5, orbitChoiceValid fiveTree36Shape fiveTree36Fix6 305 q := by decide +kernel
private theorem ok6 : ∀ q ∈ fiveTree36Wires6_6, orbitChoiceValid fiveTree36Shape fiveTree36Fix6 305 q := by decide +kernel
private theorem ok7 : ∀ q ∈ fiveTree36Wires6_7, orbitChoiceValid fiveTree36Shape fiveTree36Fix6 305 q := by decide +kernel

theorem fiveTree36OrbitOK6 : ∀ q ∈ fiveTree36Wires6, orbitChoiceValid fiveTree36Shape fiveTree36Fix6 305 q := by
  intro q h
  simp only [fiveTree36Wires6, List.mem_append] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h
  · exact ok6 q h
  · exact ok7 q h

end UnionClosedBoundary.FiniteMask
