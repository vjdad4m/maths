import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_20_0 : ∀ q ∈ lpWires17_20_0, orbitChoiceFast tenOrbitShape17 lpAssume17_20 333 q := by decide +kernel
private theorem lpOrbitChunk17_20_1 : ∀ q ∈ lpWires17_20_1, orbitChoiceFast tenOrbitShape17 lpAssume17_20 333 q := by decide +kernel
private theorem lpOrbitChunk17_20_2 : ∀ q ∈ lpWires17_20_2, orbitChoiceFast tenOrbitShape17 lpAssume17_20 333 q := by decide +kernel
private theorem lpOrbitOk17_20_fast : ∀ q ∈ lpWires17_20, orbitChoiceFast tenOrbitShape17 lpAssume17_20 333 q := by
  intro q h
  simp only [lpWires17_20,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk17_20_0 _ h
  · exact lpOrbitChunk17_20_1 _ h
  · exact lpOrbitChunk17_20_2 _ h

theorem lpOrbitOk17_20 : ∀ q ∈ lpWires17_20, orbitChoiceValid tenOrbitShape17 lpAssume17_20 333 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_20 333 q (by decide +kernel) (lpOrbitOk17_20_fast _ h)

end UnionClosedBoundary.FiniteMask
