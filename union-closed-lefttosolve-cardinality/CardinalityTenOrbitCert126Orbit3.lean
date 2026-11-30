import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_3_0 : ∀ q ∈ lpWires126_3_0, orbitChoiceFast tenOrbitShape126 lpAssume126_3 25 q := by decide +kernel
private theorem lpOrbitChunk126_3_1 : ∀ q ∈ lpWires126_3_1, orbitChoiceFast tenOrbitShape126 lpAssume126_3 25 q := by decide +kernel
private theorem lpOrbitChunk126_3_2 : ∀ q ∈ lpWires126_3_2, orbitChoiceFast tenOrbitShape126 lpAssume126_3 25 q := by decide +kernel
private theorem lpOrbitChunk126_3_3 : ∀ q ∈ lpWires126_3_3, orbitChoiceFast tenOrbitShape126 lpAssume126_3 25 q := by decide +kernel
private theorem lpOrbitChunk126_3_4 : ∀ q ∈ lpWires126_3_4, orbitChoiceFast tenOrbitShape126 lpAssume126_3 25 q := by decide +kernel
private theorem lpOrbitChunk126_3_5 : ∀ q ∈ lpWires126_3_5, orbitChoiceFast tenOrbitShape126 lpAssume126_3 25 q := by decide +kernel
private theorem lpOrbitOk126_3_fast : ∀ q ∈ lpWires126_3, orbitChoiceFast tenOrbitShape126 lpAssume126_3 25 q := by
  intro q h
  simp only [lpWires126_3,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact lpOrbitChunk126_3_0 _ h
  · exact lpOrbitChunk126_3_1 _ h
  · exact lpOrbitChunk126_3_2 _ h
  · exact lpOrbitChunk126_3_3 _ h
  · exact lpOrbitChunk126_3_4 _ h
  · exact lpOrbitChunk126_3_5 _ h

theorem lpOrbitOk126_3 : ∀ q ∈ lpWires126_3, orbitChoiceValid tenOrbitShape126 lpAssume126_3 25 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape126 lpAssume126_3 25 q (by decide +kernel) (lpOrbitOk126_3_fast _ h)

end UnionClosedBoundary.FiniteMask
