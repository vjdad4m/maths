import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_32_0 : ∀ q ∈ lpWires35_32_0, orbitChoiceFast tenOrbitShape35 lpAssume35_32 161 q := by decide +kernel
private theorem lpOrbitChunk35_32_1 : ∀ q ∈ lpWires35_32_1, orbitChoiceFast tenOrbitShape35 lpAssume35_32 161 q := by decide +kernel
private theorem lpOrbitOk35_32_fast : ∀ q ∈ lpWires35_32, orbitChoiceFast tenOrbitShape35 lpAssume35_32 161 q := by
  intro q h
  simp only [lpWires35_32,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk35_32_0 _ h
  · exact lpOrbitChunk35_32_1 _ h

theorem lpOrbitOk35_32 : ∀ q ∈ lpWires35_32, orbitChoiceValid tenOrbitShape35 lpAssume35_32 161 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_32 161 q (by decide +kernel) (lpOrbitOk35_32_fast _ h)

end UnionClosedBoundary.FiniteMask
