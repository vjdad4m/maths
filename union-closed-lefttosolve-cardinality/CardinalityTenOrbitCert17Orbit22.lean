import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_22_0 : ∀ q ∈ lpWires17_22_0, orbitChoiceFast tenOrbitShape17 lpAssume17_22 261 q := by decide +kernel
private theorem lpOrbitChunk17_22_1 : ∀ q ∈ lpWires17_22_1, orbitChoiceFast tenOrbitShape17 lpAssume17_22 261 q := by decide +kernel
private theorem lpOrbitOk17_22_fast : ∀ q ∈ lpWires17_22, orbitChoiceFast tenOrbitShape17 lpAssume17_22 261 q := by
  intro q h
  simp only [lpWires17_22,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk17_22_0 _ h
  · exact lpOrbitChunk17_22_1 _ h

theorem lpOrbitOk17_22 : ∀ q ∈ lpWires17_22, orbitChoiceValid tenOrbitShape17 lpAssume17_22 261 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_22 261 q (by decide +kernel) (lpOrbitOk17_22_fast _ h)

end UnionClosedBoundary.FiniteMask
