import CardinalityElevenFiveBound6At3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveBoundAt3_6Wires80_0, orbitChoiceSorted fiveCubeShape fiveBoundAt3_6Fix80 266 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveBoundAt3_6Wires80_0, orbitChoiceValid fiveCubeShape fiveBoundAt3_6Fix80 266 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast0 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩

theorem fiveBoundAt3_6OrbitOK80 : ∀ q ∈ fiveBoundAt3_6Wires80, orbitChoiceValid fiveCubeShape fiveBoundAt3_6Fix80 266 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  exact ok0

end UnionClosedBoundary.FiniteMask
