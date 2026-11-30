import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree6Wires4_0, orbitChoiceValid fiveTree6Shape fiveTree6Fix4 387 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree6Wires4_1, orbitChoiceValid fiveTree6Shape fiveTree6Fix4 387 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree6Wires4_2, orbitChoiceValid fiveTree6Shape fiveTree6Fix4 387 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveTree6Wires4_3, orbitChoiceValid fiveTree6Shape fiveTree6Fix4 387 q := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveTree6Wires4_4, orbitChoiceValid fiveTree6Shape fiveTree6Fix4 387 q := by decide +kernel
private theorem ok5 : ∀ q ∈ fiveTree6Wires4_5, orbitChoiceValid fiveTree6Shape fiveTree6Fix4 387 q := by decide +kernel
private theorem ok6 : ∀ q ∈ fiveTree6Wires4_6, orbitChoiceValid fiveTree6Shape fiveTree6Fix4 387 q := by decide +kernel
private theorem ok7 : ∀ q ∈ fiveTree6Wires4_7, orbitChoiceValid fiveTree6Shape fiveTree6Fix4 387 q := by decide +kernel
private theorem ok8 : ∀ q ∈ fiveTree6Wires4_8, orbitChoiceValid fiveTree6Shape fiveTree6Fix4 387 q := by decide +kernel

theorem fiveTree6OrbitOK4 : ∀ q ∈ fiveTree6Wires4, orbitChoiceValid fiveTree6Shape fiveTree6Fix4 387 q := by
  intro q h
  simp only [fiveTree6Wires4, List.mem_append] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h
  · exact ok6 q h
  · exact ok7 q h
  · exact ok8 q h

end UnionClosedBoundary.FiniteMask
