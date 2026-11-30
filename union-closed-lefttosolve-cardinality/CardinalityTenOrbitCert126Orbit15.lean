import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_15_0 : ∀ q ∈ lpWires126_15_0, orbitChoiceFast tenOrbitShape126 lpAssume126_15 392 q := by decide +kernel
private theorem lpOrbitChunk126_15_1 : ∀ q ∈ lpWires126_15_1, orbitChoiceFast tenOrbitShape126 lpAssume126_15 392 q := by decide +kernel
private theorem lpOrbitOk126_15_fast : ∀ q ∈ lpWires126_15, orbitChoiceFast tenOrbitShape126 lpAssume126_15 392 q := by
  intro q h
  simp only [lpWires126_15,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk126_15_0 _ h
  · exact lpOrbitChunk126_15_1 _ h

theorem lpOrbitOk126_15 : ∀ q ∈ lpWires126_15, orbitChoiceValid tenOrbitShape126 lpAssume126_15 392 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape126 lpAssume126_15 392 q (by decide +kernel) (lpOrbitOk126_15_fast _ h)

end UnionClosedBoundary.FiniteMask
