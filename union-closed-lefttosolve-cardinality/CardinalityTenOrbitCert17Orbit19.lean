import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_19_0 : ∀ q ∈ lpWires17_19_0, orbitChoiceFast tenOrbitShape17 lpAssume17_19 325 q := by decide +kernel
private theorem lpOrbitChunk17_19_1 : ∀ q ∈ lpWires17_19_1, orbitChoiceFast tenOrbitShape17 lpAssume17_19 325 q := by decide +kernel
private theorem lpOrbitChunk17_19_2 : ∀ q ∈ lpWires17_19_2, orbitChoiceFast tenOrbitShape17 lpAssume17_19 325 q := by decide +kernel
private theorem lpOrbitOk17_19_fast : ∀ q ∈ lpWires17_19, orbitChoiceFast tenOrbitShape17 lpAssume17_19 325 q := by
  intro q h
  simp only [lpWires17_19,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk17_19_0 _ h
  · exact lpOrbitChunk17_19_1 _ h
  · exact lpOrbitChunk17_19_2 _ h

theorem lpOrbitOk17_19 : ∀ q ∈ lpWires17_19, orbitChoiceValid tenOrbitShape17 lpAssume17_19 325 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_19 325 q (by decide +kernel) (lpOrbitOk17_19_fast _ h)

end UnionClosedBoundary.FiniteMask
