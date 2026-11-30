import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_25_0 : ∀ q ∈ lpWires126_25_0, orbitChoiceFast tenOrbitShape126 lpAssume126_25 200 q := by decide +kernel
private theorem lpOrbitChunk126_25_1 : ∀ q ∈ lpWires126_25_1, orbitChoiceFast tenOrbitShape126 lpAssume126_25 200 q := by decide +kernel
private theorem lpOrbitChunk126_25_2 : ∀ q ∈ lpWires126_25_2, orbitChoiceFast tenOrbitShape126 lpAssume126_25 200 q := by decide +kernel
private theorem lpOrbitOk126_25_fast : ∀ q ∈ lpWires126_25, orbitChoiceFast tenOrbitShape126 lpAssume126_25 200 q := by
  intro q h
  simp only [lpWires126_25,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk126_25_0 _ h
  · exact lpOrbitChunk126_25_1 _ h
  · exact lpOrbitChunk126_25_2 _ h

theorem lpOrbitOk126_25 : ∀ q ∈ lpWires126_25, orbitChoiceValid tenOrbitShape126 lpAssume126_25 200 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape126 lpAssume126_25 200 q (by decide +kernel) (lpOrbitOk126_25_fast _ h)

end UnionClosedBoundary.FiniteMask
