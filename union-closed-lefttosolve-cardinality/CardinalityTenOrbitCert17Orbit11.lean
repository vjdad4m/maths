import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_11_0 : ∀ q ∈ lpWires17_11_0, orbitChoiceFast tenOrbitShape17 lpAssume17_11 73 q := by decide +kernel
private theorem lpOrbitChunk17_11_1 : ∀ q ∈ lpWires17_11_1, orbitChoiceFast tenOrbitShape17 lpAssume17_11 73 q := by decide +kernel
private theorem lpOrbitOk17_11_fast : ∀ q ∈ lpWires17_11, orbitChoiceFast tenOrbitShape17 lpAssume17_11 73 q := by
  intro q h
  simp only [lpWires17_11,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk17_11_0 _ h
  · exact lpOrbitChunk17_11_1 _ h

theorem lpOrbitOk17_11 : ∀ q ∈ lpWires17_11, orbitChoiceValid tenOrbitShape17 lpAssume17_11 73 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_11 73 q (by decide +kernel) (lpOrbitOk17_11_fast _ h)

end UnionClosedBoundary.FiniteMask
