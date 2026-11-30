import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk8_3_0 : ∀ q ∈ lpWires8_3_0, orbitChoiceFast tenOrbitShape8 lpAssume8_3 391 q := by decide +kernel
private theorem lpOrbitChunk8_3_1 : ∀ q ∈ lpWires8_3_1, orbitChoiceFast tenOrbitShape8 lpAssume8_3 391 q := by decide +kernel
private theorem lpOrbitChunk8_3_2 : ∀ q ∈ lpWires8_3_2, orbitChoiceFast tenOrbitShape8 lpAssume8_3 391 q := by decide +kernel
private theorem lpOrbitChunk8_3_3 : ∀ q ∈ lpWires8_3_3, orbitChoiceFast tenOrbitShape8 lpAssume8_3 391 q := by decide +kernel
private theorem lpOrbitChunk8_3_4 : ∀ q ∈ lpWires8_3_4, orbitChoiceFast tenOrbitShape8 lpAssume8_3 391 q := by decide +kernel
private theorem lpOrbitChunk8_3_5 : ∀ q ∈ lpWires8_3_5, orbitChoiceFast tenOrbitShape8 lpAssume8_3 391 q := by decide +kernel
private theorem lpOrbitChunk8_3_6 : ∀ q ∈ lpWires8_3_6, orbitChoiceFast tenOrbitShape8 lpAssume8_3 391 q := by decide +kernel
private theorem lpOrbitChunk8_3_7 : ∀ q ∈ lpWires8_3_7, orbitChoiceFast tenOrbitShape8 lpAssume8_3 391 q := by decide +kernel
private theorem lpOrbitOk8_3_fast : ∀ q ∈ lpWires8_3, orbitChoiceFast tenOrbitShape8 lpAssume8_3 391 q := by
  intro q h
  simp only [lpWires8_3,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h
  · exact lpOrbitChunk8_3_0 _ h
  · exact lpOrbitChunk8_3_1 _ h
  · exact lpOrbitChunk8_3_2 _ h
  · exact lpOrbitChunk8_3_3 _ h
  · exact lpOrbitChunk8_3_4 _ h
  · exact lpOrbitChunk8_3_5 _ h
  · exact lpOrbitChunk8_3_6 _ h
  · exact lpOrbitChunk8_3_7 _ h

theorem lpOrbitOk8_3 : ∀ q ∈ lpWires8_3, orbitChoiceValid tenOrbitShape8 lpAssume8_3 391 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape8 lpAssume8_3 391 q (by decide +kernel) (lpOrbitOk8_3_fast _ h)

end UnionClosedBoundary.FiniteMask
