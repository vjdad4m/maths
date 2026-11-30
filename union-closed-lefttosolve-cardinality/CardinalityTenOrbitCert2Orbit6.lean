import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk2_6_0 : ∀ q ∈ lpWires2_6_0, orbitChoiceFast tenOrbitShape2 lpAssume2_6 49 q := by decide +kernel
private theorem lpOrbitChunk2_6_1 : ∀ q ∈ lpWires2_6_1, orbitChoiceFast tenOrbitShape2 lpAssume2_6 49 q := by decide +kernel
private theorem lpOrbitChunk2_6_2 : ∀ q ∈ lpWires2_6_2, orbitChoiceFast tenOrbitShape2 lpAssume2_6 49 q := by decide +kernel
private theorem lpOrbitOk2_6_fast : ∀ q ∈ lpWires2_6, orbitChoiceFast tenOrbitShape2 lpAssume2_6 49 q := by
  intro q h
  simp only [lpWires2_6,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk2_6_0 _ h
  · exact lpOrbitChunk2_6_1 _ h
  · exact lpOrbitChunk2_6_2 _ h

theorem lpOrbitOk2_6 : ∀ q ∈ lpWires2_6, orbitChoiceValid tenOrbitShape2 lpAssume2_6 49 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape2 lpAssume2_6 49 q (by decide +kernel) (lpOrbitOk2_6_fast _ h)

end UnionClosedBoundary.FiniteMask
