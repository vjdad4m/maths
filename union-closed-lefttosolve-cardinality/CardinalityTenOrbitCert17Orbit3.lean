import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_3_0 : ∀ q ∈ lpWires17_3_0, orbitChoiceFast tenOrbitShape17 lpAssume17_3 67 q := by decide +kernel
private theorem lpOrbitChunk17_3_1 : ∀ q ∈ lpWires17_3_1, orbitChoiceFast tenOrbitShape17 lpAssume17_3 67 q := by decide +kernel
private theorem lpOrbitChunk17_3_2 : ∀ q ∈ lpWires17_3_2, orbitChoiceFast tenOrbitShape17 lpAssume17_3 67 q := by decide +kernel
private theorem lpOrbitChunk17_3_3 : ∀ q ∈ lpWires17_3_3, orbitChoiceFast tenOrbitShape17 lpAssume17_3 67 q := by decide +kernel
private theorem lpOrbitChunk17_3_4 : ∀ q ∈ lpWires17_3_4, orbitChoiceFast tenOrbitShape17 lpAssume17_3 67 q := by decide +kernel
private theorem lpOrbitOk17_3_fast : ∀ q ∈ lpWires17_3, orbitChoiceFast tenOrbitShape17 lpAssume17_3 67 q := by
  intro q h
  simp only [lpWires17_3,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk17_3_0 _ h
  · exact lpOrbitChunk17_3_1 _ h
  · exact lpOrbitChunk17_3_2 _ h
  · exact lpOrbitChunk17_3_3 _ h
  · exact lpOrbitChunk17_3_4 _ h

theorem lpOrbitOk17_3 : ∀ q ∈ lpWires17_3, orbitChoiceValid tenOrbitShape17 lpAssume17_3 67 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_3 67 q (by decide +kernel) (lpOrbitOk17_3_fast _ h)

end UnionClosedBoundary.FiniteMask
