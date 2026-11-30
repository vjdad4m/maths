import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk8_4_0 : ∀ q ∈ lpWires8_4_0, orbitChoiceFast tenOrbitShape8 lpAssume8_4 387 q := by decide +kernel
private theorem lpOrbitChunk8_4_1 : ∀ q ∈ lpWires8_4_1, orbitChoiceFast tenOrbitShape8 lpAssume8_4 387 q := by decide +kernel
private theorem lpOrbitChunk8_4_2 : ∀ q ∈ lpWires8_4_2, orbitChoiceFast tenOrbitShape8 lpAssume8_4 387 q := by decide +kernel
private theorem lpOrbitChunk8_4_3 : ∀ q ∈ lpWires8_4_3, orbitChoiceFast tenOrbitShape8 lpAssume8_4 387 q := by decide +kernel
private theorem lpOrbitChunk8_4_4 : ∀ q ∈ lpWires8_4_4, orbitChoiceFast tenOrbitShape8 lpAssume8_4 387 q := by decide +kernel
private theorem lpOrbitChunk8_4_5 : ∀ q ∈ lpWires8_4_5, orbitChoiceFast tenOrbitShape8 lpAssume8_4 387 q := by decide +kernel
private theorem lpOrbitOk8_4_fast : ∀ q ∈ lpWires8_4, orbitChoiceFast tenOrbitShape8 lpAssume8_4 387 q := by
  intro q h
  simp only [lpWires8_4,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact lpOrbitChunk8_4_0 _ h
  · exact lpOrbitChunk8_4_1 _ h
  · exact lpOrbitChunk8_4_2 _ h
  · exact lpOrbitChunk8_4_3 _ h
  · exact lpOrbitChunk8_4_4 _ h
  · exact lpOrbitChunk8_4_5 _ h

theorem lpOrbitOk8_4 : ∀ q ∈ lpWires8_4, orbitChoiceValid tenOrbitShape8 lpAssume8_4 387 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape8 lpAssume8_4 387 q (by decide +kernel) (lpOrbitOk8_4_fast _ h)

end UnionClosedBoundary.FiniteMask
