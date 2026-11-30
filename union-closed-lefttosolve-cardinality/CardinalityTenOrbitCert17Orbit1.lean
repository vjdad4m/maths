import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_1_0 : ∀ q ∈ lpWires17_1_0, orbitChoiceFast tenOrbitShape17 lpAssume17_1 195 q := by decide +kernel
private theorem lpOrbitChunk17_1_1 : ∀ q ∈ lpWires17_1_1, orbitChoiceFast tenOrbitShape17 lpAssume17_1 195 q := by decide +kernel
private theorem lpOrbitChunk17_1_2 : ∀ q ∈ lpWires17_1_2, orbitChoiceFast tenOrbitShape17 lpAssume17_1 195 q := by decide +kernel
private theorem lpOrbitChunk17_1_3 : ∀ q ∈ lpWires17_1_3, orbitChoiceFast tenOrbitShape17 lpAssume17_1 195 q := by decide +kernel
private theorem lpOrbitChunk17_1_4 : ∀ q ∈ lpWires17_1_4, orbitChoiceFast tenOrbitShape17 lpAssume17_1 195 q := by decide +kernel
private theorem lpOrbitChunk17_1_5 : ∀ q ∈ lpWires17_1_5, orbitChoiceFast tenOrbitShape17 lpAssume17_1 195 q := by decide +kernel
private theorem lpOrbitChunk17_1_6 : ∀ q ∈ lpWires17_1_6, orbitChoiceFast tenOrbitShape17 lpAssume17_1 195 q := by decide +kernel
private theorem lpOrbitChunk17_1_7 : ∀ q ∈ lpWires17_1_7, orbitChoiceFast tenOrbitShape17 lpAssume17_1 195 q := by decide +kernel
private theorem lpOrbitOk17_1_fast : ∀ q ∈ lpWires17_1, orbitChoiceFast tenOrbitShape17 lpAssume17_1 195 q := by
  intro q h
  simp only [lpWires17_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h
  · exact lpOrbitChunk17_1_0 _ h
  · exact lpOrbitChunk17_1_1 _ h
  · exact lpOrbitChunk17_1_2 _ h
  · exact lpOrbitChunk17_1_3 _ h
  · exact lpOrbitChunk17_1_4 _ h
  · exact lpOrbitChunk17_1_5 _ h
  · exact lpOrbitChunk17_1_6 _ h
  · exact lpOrbitChunk17_1_7 _ h

theorem lpOrbitOk17_1 : ∀ q ∈ lpWires17_1, orbitChoiceValid tenOrbitShape17 lpAssume17_1 195 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_1 195 q (by decide +kernel) (lpOrbitOk17_1_fast _ h)

end UnionClosedBoundary.FiniteMask
