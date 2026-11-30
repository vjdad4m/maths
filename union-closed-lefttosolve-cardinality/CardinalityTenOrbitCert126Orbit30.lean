import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_30_0 : ∀ q ∈ lpWires126_30_0, orbitChoiceFast tenOrbitShape126 lpAssume126_30 203 q := by decide +kernel
private theorem lpOrbitChunk126_30_1 : ∀ q ∈ lpWires126_30_1, orbitChoiceFast tenOrbitShape126 lpAssume126_30 203 q := by decide +kernel
private theorem lpOrbitChunk126_30_2 : ∀ q ∈ lpWires126_30_2, orbitChoiceFast tenOrbitShape126 lpAssume126_30 203 q := by decide +kernel
private theorem lpOrbitOk126_30_fast : ∀ q ∈ lpWires126_30, orbitChoiceFast tenOrbitShape126 lpAssume126_30 203 q := by
  intro q h
  simp only [lpWires126_30,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk126_30_0 _ h
  · exact lpOrbitChunk126_30_1 _ h
  · exact lpOrbitChunk126_30_2 _ h

theorem lpOrbitOk126_30 : ∀ q ∈ lpWires126_30, orbitChoiceValid tenOrbitShape126 lpAssume126_30 203 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape126 lpAssume126_30 203 q (by decide +kernel) (lpOrbitOk126_30_fast _ h)

end UnionClosedBoundary.FiniteMask
