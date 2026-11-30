import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk2_11_0 : ∀ q ∈ lpWires2_11_0, orbitChoiceFast tenOrbitShape2 lpAssume2_11 85 q := by decide +kernel
private theorem lpOrbitChunk2_11_1 : ∀ q ∈ lpWires2_11_1, orbitChoiceFast tenOrbitShape2 lpAssume2_11 85 q := by decide +kernel
private theorem lpOrbitOk2_11_fast : ∀ q ∈ lpWires2_11, orbitChoiceFast tenOrbitShape2 lpAssume2_11 85 q := by
  intro q h
  simp only [lpWires2_11,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk2_11_0 _ h
  · exact lpOrbitChunk2_11_1 _ h

theorem lpOrbitOk2_11 : ∀ q ∈ lpWires2_11, orbitChoiceValid tenOrbitShape2 lpAssume2_11 85 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape2 lpAssume2_11 85 q (by decide +kernel) (lpOrbitOk2_11_fast _ h)

end UnionClosedBoundary.FiniteMask
