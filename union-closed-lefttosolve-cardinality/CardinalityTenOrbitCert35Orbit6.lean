import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_6_0 : ∀ q ∈ lpWires35_6_0, orbitChoiceFast tenOrbitShape35 lpAssume35_6 35 q := by decide +kernel
private theorem lpOrbitChunk35_6_1 : ∀ q ∈ lpWires35_6_1, orbitChoiceFast tenOrbitShape35 lpAssume35_6 35 q := by decide +kernel
private theorem lpOrbitChunk35_6_2 : ∀ q ∈ lpWires35_6_2, orbitChoiceFast tenOrbitShape35 lpAssume35_6 35 q := by decide +kernel
private theorem lpOrbitChunk35_6_3 : ∀ q ∈ lpWires35_6_3, orbitChoiceFast tenOrbitShape35 lpAssume35_6 35 q := by decide +kernel
private theorem lpOrbitOk35_6_fast : ∀ q ∈ lpWires35_6, orbitChoiceFast tenOrbitShape35 lpAssume35_6 35 q := by
  intro q h
  simp only [lpWires35_6,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h
  · exact lpOrbitChunk35_6_0 _ h
  · exact lpOrbitChunk35_6_1 _ h
  · exact lpOrbitChunk35_6_2 _ h
  · exact lpOrbitChunk35_6_3 _ h

theorem lpOrbitOk35_6 : ∀ q ∈ lpWires35_6, orbitChoiceValid tenOrbitShape35 lpAssume35_6 35 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_6 35 q (by decide +kernel) (lpOrbitOk35_6_fast _ h)

end UnionClosedBoundary.FiniteMask
