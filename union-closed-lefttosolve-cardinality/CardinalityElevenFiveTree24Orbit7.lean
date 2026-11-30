import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree24Wires7_0, orbitChoiceValid fiveTree24Shape fiveTree24Fix7 103 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree24Wires7_1, orbitChoiceValid fiveTree24Shape fiveTree24Fix7 103 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree24Wires7_2, orbitChoiceValid fiveTree24Shape fiveTree24Fix7 103 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveTree24Wires7_3, orbitChoiceValid fiveTree24Shape fiveTree24Fix7 103 q := by decide +kernel

theorem fiveTree24OrbitOK7 : ∀ q ∈ fiveTree24Wires7, orbitChoiceValid fiveTree24Shape fiveTree24Fix7 103 q := by
  intro q h
  simp only [fiveTree24Wires7, List.mem_append] at h
  rcases h with (((h|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h

end UnionClosedBoundary.FiniteMask
