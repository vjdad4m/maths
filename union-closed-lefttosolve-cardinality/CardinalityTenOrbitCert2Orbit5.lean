import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk2_5_0 : ∀ q ∈ lpWires2_5_0, orbitChoiceFast tenOrbitShape2 lpAssume2_5 51 q := by decide +kernel
private theorem lpOrbitChunk2_5_1 : ∀ q ∈ lpWires2_5_1, orbitChoiceFast tenOrbitShape2 lpAssume2_5 51 q := by decide +kernel
private theorem lpOrbitChunk2_5_2 : ∀ q ∈ lpWires2_5_2, orbitChoiceFast tenOrbitShape2 lpAssume2_5 51 q := by decide +kernel
private theorem lpOrbitChunk2_5_3 : ∀ q ∈ lpWires2_5_3, orbitChoiceFast tenOrbitShape2 lpAssume2_5 51 q := by decide +kernel
private theorem lpOrbitChunk2_5_4 : ∀ q ∈ lpWires2_5_4, orbitChoiceFast tenOrbitShape2 lpAssume2_5 51 q := by decide +kernel
private theorem lpOrbitOk2_5_fast : ∀ q ∈ lpWires2_5, orbitChoiceFast tenOrbitShape2 lpAssume2_5 51 q := by
  intro q h
  simp only [lpWires2_5,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk2_5_0 _ h
  · exact lpOrbitChunk2_5_1 _ h
  · exact lpOrbitChunk2_5_2 _ h
  · exact lpOrbitChunk2_5_3 _ h
  · exact lpOrbitChunk2_5_4 _ h

theorem lpOrbitOk2_5 : ∀ q ∈ lpWires2_5, orbitChoiceValid tenOrbitShape2 lpAssume2_5 51 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape2 lpAssume2_5 51 q (by decide +kernel) (lpOrbitOk2_5_fast _ h)

end UnionClosedBoundary.FiniteMask
