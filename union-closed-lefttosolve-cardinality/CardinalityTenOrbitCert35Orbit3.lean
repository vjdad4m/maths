import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_3_0 : ∀ q ∈ lpWires35_3_0, orbitChoiceFast tenOrbitShape35 lpAssume35_3 97 q := by decide +kernel
private theorem lpOrbitChunk35_3_1 : ∀ q ∈ lpWires35_3_1, orbitChoiceFast tenOrbitShape35 lpAssume35_3 97 q := by decide +kernel
private theorem lpOrbitChunk35_3_2 : ∀ q ∈ lpWires35_3_2, orbitChoiceFast tenOrbitShape35 lpAssume35_3 97 q := by decide +kernel
private theorem lpOrbitChunk35_3_3 : ∀ q ∈ lpWires35_3_3, orbitChoiceFast tenOrbitShape35 lpAssume35_3 97 q := by decide +kernel
private theorem lpOrbitChunk35_3_4 : ∀ q ∈ lpWires35_3_4, orbitChoiceFast tenOrbitShape35 lpAssume35_3 97 q := by decide +kernel
private theorem lpOrbitOk35_3_fast : ∀ q ∈ lpWires35_3, orbitChoiceFast tenOrbitShape35 lpAssume35_3 97 q := by
  intro q h
  simp only [lpWires35_3,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk35_3_0 _ h
  · exact lpOrbitChunk35_3_1 _ h
  · exact lpOrbitChunk35_3_2 _ h
  · exact lpOrbitChunk35_3_3 _ h
  · exact lpOrbitChunk35_3_4 _ h

theorem lpOrbitOk35_3 : ∀ q ∈ lpWires35_3, orbitChoiceValid tenOrbitShape35 lpAssume35_3 97 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_3 97 q (by decide +kernel) (lpOrbitOk35_3_fast _ h)

end UnionClosedBoundary.FiniteMask
