import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk2_7_0 : ∀ q ∈ lpWires2_7_0, orbitChoiceFast tenOrbitShape2 lpAssume2_7 19 q := by decide +kernel
private theorem lpOrbitChunk2_7_1 : ∀ q ∈ lpWires2_7_1, orbitChoiceFast tenOrbitShape2 lpAssume2_7 19 q := by decide +kernel
private theorem lpOrbitChunk2_7_2 : ∀ q ∈ lpWires2_7_2, orbitChoiceFast tenOrbitShape2 lpAssume2_7 19 q := by decide +kernel
private theorem lpOrbitOk2_7_fast : ∀ q ∈ lpWires2_7, orbitChoiceFast tenOrbitShape2 lpAssume2_7 19 q := by
  intro q h
  simp only [lpWires2_7,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk2_7_0 _ h
  · exact lpOrbitChunk2_7_1 _ h
  · exact lpOrbitChunk2_7_2 _ h

theorem lpOrbitOk2_7 : ∀ q ∈ lpWires2_7, orbitChoiceValid tenOrbitShape2 lpAssume2_7 19 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape2 lpAssume2_7 19 q (by decide +kernel) (lpOrbitOk2_7_fast _ h)

end UnionClosedBoundary.FiniteMask
