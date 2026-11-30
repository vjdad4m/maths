import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk8_2_0 : ∀ q ∈ lpWires8_2_0, orbitChoiceFast tenOrbitShape8 lpAssume8_2 131 q := by decide +kernel
private theorem lpOrbitChunk8_2_1 : ∀ q ∈ lpWires8_2_1, orbitChoiceFast tenOrbitShape8 lpAssume8_2 131 q := by decide +kernel
private theorem lpOrbitChunk8_2_2 : ∀ q ∈ lpWires8_2_2, orbitChoiceFast tenOrbitShape8 lpAssume8_2 131 q := by decide +kernel
private theorem lpOrbitChunk8_2_3 : ∀ q ∈ lpWires8_2_3, orbitChoiceFast tenOrbitShape8 lpAssume8_2 131 q := by decide +kernel
private theorem lpOrbitChunk8_2_4 : ∀ q ∈ lpWires8_2_4, orbitChoiceFast tenOrbitShape8 lpAssume8_2 131 q := by decide +kernel
private theorem lpOrbitChunk8_2_5 : ∀ q ∈ lpWires8_2_5, orbitChoiceFast tenOrbitShape8 lpAssume8_2 131 q := by decide +kernel
private theorem lpOrbitOk8_2_fast : ∀ q ∈ lpWires8_2, orbitChoiceFast tenOrbitShape8 lpAssume8_2 131 q := by
  intro q h
  simp only [lpWires8_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact lpOrbitChunk8_2_0 _ h
  · exact lpOrbitChunk8_2_1 _ h
  · exact lpOrbitChunk8_2_2 _ h
  · exact lpOrbitChunk8_2_3 _ h
  · exact lpOrbitChunk8_2_4 _ h
  · exact lpOrbitChunk8_2_5 _ h

theorem lpOrbitOk8_2 : ∀ q ∈ lpWires8_2, orbitChoiceValid tenOrbitShape8 lpAssume8_2 131 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape8 lpAssume8_2 131 q (by decide +kernel) (lpOrbitOk8_2_fast _ h)

end UnionClosedBoundary.FiniteMask
