import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_29_0 : ∀ q ∈ lpWires35_29_0, orbitChoiceFast tenOrbitShape35 lpAssume35_29 165 q := by decide +kernel
private theorem lpOrbitChunk35_29_1 : ∀ q ∈ lpWires35_29_1, orbitChoiceFast tenOrbitShape35 lpAssume35_29 165 q := by decide +kernel
private theorem lpOrbitChunk35_29_2 : ∀ q ∈ lpWires35_29_2, orbitChoiceFast tenOrbitShape35 lpAssume35_29 165 q := by decide +kernel
private theorem lpOrbitOk35_29_fast : ∀ q ∈ lpWires35_29, orbitChoiceFast tenOrbitShape35 lpAssume35_29 165 q := by
  intro q h
  simp only [lpWires35_29,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk35_29_0 _ h
  · exact lpOrbitChunk35_29_1 _ h
  · exact lpOrbitChunk35_29_2 _ h

theorem lpOrbitOk35_29 : ∀ q ∈ lpWires35_29, orbitChoiceValid tenOrbitShape35 lpAssume35_29 165 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_29 165 q (by decide +kernel) (lpOrbitOk35_29_fast _ h)

end UnionClosedBoundary.FiniteMask
