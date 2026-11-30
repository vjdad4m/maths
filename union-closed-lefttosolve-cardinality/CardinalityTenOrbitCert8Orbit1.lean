import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk8_1_0 : ∀ q ∈ lpWires8_1_0, orbitChoiceFast tenOrbitShape8 lpAssume8_1 135 q := by decide +kernel
private theorem lpOrbitChunk8_1_1 : ∀ q ∈ lpWires8_1_1, orbitChoiceFast tenOrbitShape8 lpAssume8_1 135 q := by decide +kernel
private theorem lpOrbitChunk8_1_2 : ∀ q ∈ lpWires8_1_2, orbitChoiceFast tenOrbitShape8 lpAssume8_1 135 q := by decide +kernel
private theorem lpOrbitChunk8_1_3 : ∀ q ∈ lpWires8_1_3, orbitChoiceFast tenOrbitShape8 lpAssume8_1 135 q := by decide +kernel
private theorem lpOrbitChunk8_1_4 : ∀ q ∈ lpWires8_1_4, orbitChoiceFast tenOrbitShape8 lpAssume8_1 135 q := by decide +kernel
private theorem lpOrbitChunk8_1_5 : ∀ q ∈ lpWires8_1_5, orbitChoiceFast tenOrbitShape8 lpAssume8_1 135 q := by decide +kernel
private theorem lpOrbitChunk8_1_6 : ∀ q ∈ lpWires8_1_6, orbitChoiceFast tenOrbitShape8 lpAssume8_1 135 q := by decide +kernel
private theorem lpOrbitChunk8_1_7 : ∀ q ∈ lpWires8_1_7, orbitChoiceFast tenOrbitShape8 lpAssume8_1 135 q := by decide +kernel
private theorem lpOrbitOk8_1_fast : ∀ q ∈ lpWires8_1, orbitChoiceFast tenOrbitShape8 lpAssume8_1 135 q := by
  intro q h
  simp only [lpWires8_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h
  · exact lpOrbitChunk8_1_0 _ h
  · exact lpOrbitChunk8_1_1 _ h
  · exact lpOrbitChunk8_1_2 _ h
  · exact lpOrbitChunk8_1_3 _ h
  · exact lpOrbitChunk8_1_4 _ h
  · exact lpOrbitChunk8_1_5 _ h
  · exact lpOrbitChunk8_1_6 _ h
  · exact lpOrbitChunk8_1_7 _ h

theorem lpOrbitOk8_1 : ∀ q ∈ lpWires8_1, orbitChoiceValid tenOrbitShape8 lpAssume8_1 135 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape8 lpAssume8_1 135 q (by decide +kernel) (lpOrbitOk8_1_fast _ h)

end UnionClosedBoundary.FiniteMask
