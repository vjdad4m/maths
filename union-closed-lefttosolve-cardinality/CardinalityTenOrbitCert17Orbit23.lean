import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_23_0 : ∀ q ∈ lpWires17_23_0, orbitChoiceFast tenOrbitShape17 lpAssume17_23 69 q := by decide +kernel
private theorem lpOrbitChunk17_23_1 : ∀ q ∈ lpWires17_23_1, orbitChoiceFast tenOrbitShape17 lpAssume17_23 69 q := by decide +kernel
private theorem lpOrbitOk17_23_fast : ∀ q ∈ lpWires17_23, orbitChoiceFast tenOrbitShape17 lpAssume17_23 69 q := by
  intro q h
  simp only [lpWires17_23,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk17_23_0 _ h
  · exact lpOrbitChunk17_23_1 _ h

theorem lpOrbitOk17_23 : ∀ q ∈ lpWires17_23, orbitChoiceValid tenOrbitShape17 lpAssume17_23 69 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_23 69 q (by decide +kernel) (lpOrbitOk17_23_fast _ h)

end UnionClosedBoundary.FiniteMask
