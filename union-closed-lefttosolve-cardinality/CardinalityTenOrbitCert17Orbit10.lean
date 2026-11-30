import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_10_0 : ∀ q ∈ lpWires17_10_0, orbitChoiceFast tenOrbitShape17 lpAssume17_10 265 q := by decide +kernel
private theorem lpOrbitChunk17_10_1 : ∀ q ∈ lpWires17_10_1, orbitChoiceFast tenOrbitShape17 lpAssume17_10 265 q := by decide +kernel
private theorem lpOrbitOk17_10_fast : ∀ q ∈ lpWires17_10, orbitChoiceFast tenOrbitShape17 lpAssume17_10 265 q := by
  intro q h
  simp only [lpWires17_10,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk17_10_0 _ h
  · exact lpOrbitChunk17_10_1 _ h

theorem lpOrbitOk17_10 : ∀ q ∈ lpWires17_10, orbitChoiceValid tenOrbitShape17 lpAssume17_10 265 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_10 265 q (by decide +kernel) (lpOrbitOk17_10_fast _ h)

end UnionClosedBoundary.FiniteMask
