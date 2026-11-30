import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_5_0 : ∀ q ∈ lpWires35_5_0, orbitChoiceFast tenOrbitShape35 lpAssume35_5 103 q := by decide +kernel
private theorem lpOrbitChunk35_5_1 : ∀ q ∈ lpWires35_5_1, orbitChoiceFast tenOrbitShape35 lpAssume35_5 103 q := by decide +kernel
private theorem lpOrbitChunk35_5_2 : ∀ q ∈ lpWires35_5_2, orbitChoiceFast tenOrbitShape35 lpAssume35_5 103 q := by decide +kernel
private theorem lpOrbitChunk35_5_3 : ∀ q ∈ lpWires35_5_3, orbitChoiceFast tenOrbitShape35 lpAssume35_5 103 q := by decide +kernel
private theorem lpOrbitChunk35_5_4 : ∀ q ∈ lpWires35_5_4, orbitChoiceFast tenOrbitShape35 lpAssume35_5 103 q := by decide +kernel
private theorem lpOrbitOk35_5_fast : ∀ q ∈ lpWires35_5, orbitChoiceFast tenOrbitShape35 lpAssume35_5 103 q := by
  intro q h
  simp only [lpWires35_5,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk35_5_0 _ h
  · exact lpOrbitChunk35_5_1 _ h
  · exact lpOrbitChunk35_5_2 _ h
  · exact lpOrbitChunk35_5_3 _ h
  · exact lpOrbitChunk35_5_4 _ h

theorem lpOrbitOk35_5 : ∀ q ∈ lpWires35_5, orbitChoiceValid tenOrbitShape35 lpAssume35_5 103 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_5 103 q (by decide +kernel) (lpOrbitOk35_5_fast _ h)

end UnionClosedBoundary.FiniteMask
