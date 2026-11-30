import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_34_0 : ∀ q ∈ lpWires35_34_0, orbitChoiceFast tenOrbitShape35 lpAssume35_34 420 q := by decide +kernel
private theorem lpOrbitChunk35_34_1 : ∀ q ∈ lpWires35_34_1, orbitChoiceFast tenOrbitShape35 lpAssume35_34 420 q := by decide +kernel
private theorem lpOrbitOk35_34_fast : ∀ q ∈ lpWires35_34, orbitChoiceFast tenOrbitShape35 lpAssume35_34 420 q := by
  intro q h
  simp only [lpWires35_34,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk35_34_0 _ h
  · exact lpOrbitChunk35_34_1 _ h

theorem lpOrbitOk35_34 : ∀ q ∈ lpWires35_34, orbitChoiceValid tenOrbitShape35 lpAssume35_34 420 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_34 420 q (by decide +kernel) (lpOrbitOk35_34_fast _ h)

end UnionClosedBoundary.FiniteMask
