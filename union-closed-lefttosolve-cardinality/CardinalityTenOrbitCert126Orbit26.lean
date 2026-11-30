import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_26_0 : ∀ q ∈ lpWires126_26_0, orbitChoiceFast tenOrbitShape126 lpAssume126_26 216 q := by decide +kernel
private theorem lpOrbitChunk126_26_1 : ∀ q ∈ lpWires126_26_1, orbitChoiceFast tenOrbitShape126 lpAssume126_26 216 q := by decide +kernel
private theorem lpOrbitChunk126_26_2 : ∀ q ∈ lpWires126_26_2, orbitChoiceFast tenOrbitShape126 lpAssume126_26 216 q := by decide +kernel
private theorem lpOrbitOk126_26_fast : ∀ q ∈ lpWires126_26, orbitChoiceFast tenOrbitShape126 lpAssume126_26 216 q := by
  intro q h
  simp only [lpWires126_26,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk126_26_0 _ h
  · exact lpOrbitChunk126_26_1 _ h
  · exact lpOrbitChunk126_26_2 _ h

theorem lpOrbitOk126_26 : ∀ q ∈ lpWires126_26, orbitChoiceValid tenOrbitShape126 lpAssume126_26 216 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape126 lpAssume126_26 216 q (by decide +kernel) (lpOrbitOk126_26_fast _ h)

end UnionClosedBoundary.FiniteMask
