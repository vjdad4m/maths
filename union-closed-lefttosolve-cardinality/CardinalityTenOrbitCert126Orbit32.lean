import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_32_0 : ∀ q ∈ lpWires126_32_0, orbitChoiceFast tenOrbitShape126 lpAssume126_32 74 q := by decide +kernel
private theorem lpOrbitChunk126_32_1 : ∀ q ∈ lpWires126_32_1, orbitChoiceFast tenOrbitShape126 lpAssume126_32 74 q := by decide +kernel
private theorem lpOrbitOk126_32_fast : ∀ q ∈ lpWires126_32, orbitChoiceFast tenOrbitShape126 lpAssume126_32 74 q := by
  intro q h
  simp only [lpWires126_32,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk126_32_0 _ h
  · exact lpOrbitChunk126_32_1 _ h

theorem lpOrbitOk126_32 : ∀ q ∈ lpWires126_32, orbitChoiceValid tenOrbitShape126 lpAssume126_32 74 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape126 lpAssume126_32 74 q (by decide +kernel) (lpOrbitOk126_32_fast _ h)

end UnionClosedBoundary.FiniteMask
