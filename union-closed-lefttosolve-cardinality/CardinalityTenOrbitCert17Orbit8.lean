import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_8_0 : ∀ q ∈ lpWires17_8_0, orbitChoiceFast tenOrbitShape17 lpAssume17_8 331 q := by decide +kernel
private theorem lpOrbitChunk17_8_1 : ∀ q ∈ lpWires17_8_1, orbitChoiceFast tenOrbitShape17 lpAssume17_8 331 q := by decide +kernel
private theorem lpOrbitChunk17_8_2 : ∀ q ∈ lpWires17_8_2, orbitChoiceFast tenOrbitShape17 lpAssume17_8 331 q := by decide +kernel
private theorem lpOrbitOk17_8_fast : ∀ q ∈ lpWires17_8, orbitChoiceFast tenOrbitShape17 lpAssume17_8 331 q := by
  intro q h
  simp only [lpWires17_8,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk17_8_0 _ h
  · exact lpOrbitChunk17_8_1 _ h
  · exact lpOrbitChunk17_8_2 _ h

theorem lpOrbitOk17_8 : ∀ q ∈ lpWires17_8, orbitChoiceValid tenOrbitShape17 lpAssume17_8 331 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_8 331 q (by decide +kernel) (lpOrbitOk17_8_fast _ h)

end UnionClosedBoundary.FiniteMask
