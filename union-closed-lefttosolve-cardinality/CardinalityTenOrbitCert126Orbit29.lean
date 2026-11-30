import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_29_0 : ∀ q ∈ lpWires126_29_0, orbitChoiceFast tenOrbitShape126 lpAssume126_29 218 q := by decide +kernel
private theorem lpOrbitChunk126_29_1 : ∀ q ∈ lpWires126_29_1, orbitChoiceFast tenOrbitShape126 lpAssume126_29 218 q := by decide +kernel
private theorem lpOrbitChunk126_29_2 : ∀ q ∈ lpWires126_29_2, orbitChoiceFast tenOrbitShape126 lpAssume126_29 218 q := by decide +kernel
private theorem lpOrbitOk126_29_fast : ∀ q ∈ lpWires126_29, orbitChoiceFast tenOrbitShape126 lpAssume126_29 218 q := by
  intro q h
  simp only [lpWires126_29,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk126_29_0 _ h
  · exact lpOrbitChunk126_29_1 _ h
  · exact lpOrbitChunk126_29_2 _ h

theorem lpOrbitOk126_29 : ∀ q ∈ lpWires126_29, orbitChoiceValid tenOrbitShape126 lpAssume126_29 218 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape126 lpAssume126_29 218 q (by decide +kernel) (lpOrbitOk126_29_fast _ h)

end UnionClosedBoundary.FiniteMask
