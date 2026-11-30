import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_30_0 : ∀ q ∈ lpWires35_30_0, orbitChoiceFast tenOrbitShape35 lpAssume35_30 421 q := by decide +kernel
private theorem lpOrbitChunk35_30_1 : ∀ q ∈ lpWires35_30_1, orbitChoiceFast tenOrbitShape35 lpAssume35_30 421 q := by decide +kernel
private theorem lpOrbitChunk35_30_2 : ∀ q ∈ lpWires35_30_2, orbitChoiceFast tenOrbitShape35 lpAssume35_30 421 q := by decide +kernel
private theorem lpOrbitOk35_30_fast : ∀ q ∈ lpWires35_30, orbitChoiceFast tenOrbitShape35 lpAssume35_30 421 q := by
  intro q h
  simp only [lpWires35_30,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk35_30_0 _ h
  · exact lpOrbitChunk35_30_1 _ h
  · exact lpOrbitChunk35_30_2 _ h

theorem lpOrbitOk35_30 : ∀ q ∈ lpWires35_30, orbitChoiceValid tenOrbitShape35 lpAssume35_30 421 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_30 421 q (by decide +kernel) (lpOrbitOk35_30_fast _ h)

end UnionClosedBoundary.FiniteMask
