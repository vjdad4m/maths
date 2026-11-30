import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_12_0 : ∀ q ∈ lpWires35_12_0, orbitChoiceFast tenOrbitShape35 lpAssume35_12 357 q := by decide +kernel
private theorem lpOrbitChunk35_12_1 : ∀ q ∈ lpWires35_12_1, orbitChoiceFast tenOrbitShape35 lpAssume35_12 357 q := by decide +kernel
private theorem lpOrbitChunk35_12_2 : ∀ q ∈ lpWires35_12_2, orbitChoiceFast tenOrbitShape35 lpAssume35_12 357 q := by decide +kernel
private theorem lpOrbitOk35_12_fast : ∀ q ∈ lpWires35_12, orbitChoiceFast tenOrbitShape35 lpAssume35_12 357 q := by
  intro q h
  simp only [lpWires35_12,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk35_12_0 _ h
  · exact lpOrbitChunk35_12_1 _ h
  · exact lpOrbitChunk35_12_2 _ h

theorem lpOrbitOk35_12 : ∀ q ∈ lpWires35_12, orbitChoiceValid tenOrbitShape35 lpAssume35_12 357 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_12 357 q (by decide +kernel) (lpOrbitOk35_12_fast _ h)

end UnionClosedBoundary.FiniteMask
