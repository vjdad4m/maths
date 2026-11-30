import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk8_9_0 : ∀ q ∈ lpWires8_9_0, orbitChoiceFast tenOrbitShape8 lpAssume8_9 265 q := by decide +kernel
private theorem lpOrbitChunk8_9_1 : ∀ q ∈ lpWires8_9_1, orbitChoiceFast tenOrbitShape8 lpAssume8_9 265 q := by decide +kernel
private theorem lpOrbitChunk8_9_2 : ∀ q ∈ lpWires8_9_2, orbitChoiceFast tenOrbitShape8 lpAssume8_9 265 q := by decide +kernel
private theorem lpOrbitOk8_9_fast : ∀ q ∈ lpWires8_9, orbitChoiceFast tenOrbitShape8 lpAssume8_9 265 q := by
  intro q h
  simp only [lpWires8_9,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk8_9_0 _ h
  · exact lpOrbitChunk8_9_1 _ h
  · exact lpOrbitChunk8_9_2 _ h

theorem lpOrbitOk8_9 : ∀ q ∈ lpWires8_9, orbitChoiceValid tenOrbitShape8 lpAssume8_9 265 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape8 lpAssume8_9 265 q (by decide +kernel) (lpOrbitOk8_9_fast _ h)

end UnionClosedBoundary.FiniteMask
