import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_2_0 : ∀ q ∈ lpWires17_2_0, orbitChoiceFast tenOrbitShape17 lpAssume17_2 199 q := by decide +kernel
private theorem lpOrbitChunk17_2_1 : ∀ q ∈ lpWires17_2_1, orbitChoiceFast tenOrbitShape17 lpAssume17_2 199 q := by decide +kernel
private theorem lpOrbitChunk17_2_2 : ∀ q ∈ lpWires17_2_2, orbitChoiceFast tenOrbitShape17 lpAssume17_2 199 q := by decide +kernel
private theorem lpOrbitChunk17_2_3 : ∀ q ∈ lpWires17_2_3, orbitChoiceFast tenOrbitShape17 lpAssume17_2 199 q := by decide +kernel
private theorem lpOrbitChunk17_2_4 : ∀ q ∈ lpWires17_2_4, orbitChoiceFast tenOrbitShape17 lpAssume17_2 199 q := by decide +kernel
private theorem lpOrbitChunk17_2_5 : ∀ q ∈ lpWires17_2_5, orbitChoiceFast tenOrbitShape17 lpAssume17_2 199 q := by decide +kernel
private theorem lpOrbitChunk17_2_6 : ∀ q ∈ lpWires17_2_6, orbitChoiceFast tenOrbitShape17 lpAssume17_2 199 q := by decide +kernel
private theorem lpOrbitChunk17_2_7 : ∀ q ∈ lpWires17_2_7, orbitChoiceFast tenOrbitShape17 lpAssume17_2 199 q := by decide +kernel
private theorem lpOrbitOk17_2_fast : ∀ q ∈ lpWires17_2, orbitChoiceFast tenOrbitShape17 lpAssume17_2 199 q := by
  intro q h
  simp only [lpWires17_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h
  · exact lpOrbitChunk17_2_0 _ h
  · exact lpOrbitChunk17_2_1 _ h
  · exact lpOrbitChunk17_2_2 _ h
  · exact lpOrbitChunk17_2_3 _ h
  · exact lpOrbitChunk17_2_4 _ h
  · exact lpOrbitChunk17_2_5 _ h
  · exact lpOrbitChunk17_2_6 _ h
  · exact lpOrbitChunk17_2_7 _ h

theorem lpOrbitOk17_2 : ∀ q ∈ lpWires17_2, orbitChoiceValid tenOrbitShape17 lpAssume17_2 199 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_2 199 q (by decide +kernel) (lpOrbitOk17_2_fast _ h)

end UnionClosedBoundary.FiniteMask
