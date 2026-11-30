import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_5_0 : ∀ q ∈ lpWires126_5_0, orbitChoiceFast tenOrbitShape126 lpAssume126_5 120 q := by decide +kernel
private theorem lpOrbitChunk126_5_1 : ∀ q ∈ lpWires126_5_1, orbitChoiceFast tenOrbitShape126 lpAssume126_5 120 q := by decide +kernel
private theorem lpOrbitChunk126_5_2 : ∀ q ∈ lpWires126_5_2, orbitChoiceFast tenOrbitShape126 lpAssume126_5 120 q := by decide +kernel
private theorem lpOrbitChunk126_5_3 : ∀ q ∈ lpWires126_5_3, orbitChoiceFast tenOrbitShape126 lpAssume126_5 120 q := by decide +kernel
private theorem lpOrbitChunk126_5_4 : ∀ q ∈ lpWires126_5_4, orbitChoiceFast tenOrbitShape126 lpAssume126_5 120 q := by decide +kernel
private theorem lpOrbitOk126_5_fast : ∀ q ∈ lpWires126_5, orbitChoiceFast tenOrbitShape126 lpAssume126_5 120 q := by
  intro q h
  simp only [lpWires126_5,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk126_5_0 _ h
  · exact lpOrbitChunk126_5_1 _ h
  · exact lpOrbitChunk126_5_2 _ h
  · exact lpOrbitChunk126_5_3 _ h
  · exact lpOrbitChunk126_5_4 _ h

theorem lpOrbitOk126_5 : ∀ q ∈ lpWires126_5, orbitChoiceValid tenOrbitShape126 lpAssume126_5 120 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape126 lpAssume126_5 120 q (by decide +kernel) (lpOrbitOk126_5_fast _ h)

end UnionClosedBoundary.FiniteMask
