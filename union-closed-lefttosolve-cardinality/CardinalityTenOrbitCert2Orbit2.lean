import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk2_2_0 : ∀ q ∈ lpWires2_2_0, orbitChoiceFast tenOrbitShape2 lpAssume2_2 7 q := by decide +kernel
private theorem lpOrbitChunk2_2_1 : ∀ q ∈ lpWires2_2_1, orbitChoiceFast tenOrbitShape2 lpAssume2_2 7 q := by decide +kernel
private theorem lpOrbitChunk2_2_2 : ∀ q ∈ lpWires2_2_2, orbitChoiceFast tenOrbitShape2 lpAssume2_2 7 q := by decide +kernel
private theorem lpOrbitChunk2_2_3 : ∀ q ∈ lpWires2_2_3, orbitChoiceFast tenOrbitShape2 lpAssume2_2 7 q := by decide +kernel
private theorem lpOrbitChunk2_2_4 : ∀ q ∈ lpWires2_2_4, orbitChoiceFast tenOrbitShape2 lpAssume2_2 7 q := by decide +kernel
private theorem lpOrbitChunk2_2_5 : ∀ q ∈ lpWires2_2_5, orbitChoiceFast tenOrbitShape2 lpAssume2_2 7 q := by decide +kernel
private theorem lpOrbitChunk2_2_6 : ∀ q ∈ lpWires2_2_6, orbitChoiceFast tenOrbitShape2 lpAssume2_2 7 q := by decide +kernel
private theorem lpOrbitOk2_2_fast : ∀ q ∈ lpWires2_2, orbitChoiceFast tenOrbitShape2 lpAssume2_2 7 q := by
  intro q h
  simp only [lpWires2_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h
  · exact lpOrbitChunk2_2_0 _ h
  · exact lpOrbitChunk2_2_1 _ h
  · exact lpOrbitChunk2_2_2 _ h
  · exact lpOrbitChunk2_2_3 _ h
  · exact lpOrbitChunk2_2_4 _ h
  · exact lpOrbitChunk2_2_5 _ h
  · exact lpOrbitChunk2_2_6 _ h

theorem lpOrbitOk2_2 : ∀ q ∈ lpWires2_2, orbitChoiceValid tenOrbitShape2 lpAssume2_2 7 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape2 lpAssume2_2 7 q (by decide +kernel) (lpOrbitOk2_2_fast _ h)

end UnionClosedBoundary.FiniteMask
