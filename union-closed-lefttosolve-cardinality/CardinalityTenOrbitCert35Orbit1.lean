import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_1_0 : ∀ q ∈ lpWires35_1_0, orbitChoiceFast tenOrbitShape35 lpAssume35_1 99 q := by decide +kernel
private theorem lpOrbitChunk35_1_1 : ∀ q ∈ lpWires35_1_1, orbitChoiceFast tenOrbitShape35 lpAssume35_1 99 q := by decide +kernel
private theorem lpOrbitChunk35_1_2 : ∀ q ∈ lpWires35_1_2, orbitChoiceFast tenOrbitShape35 lpAssume35_1 99 q := by decide +kernel
private theorem lpOrbitChunk35_1_3 : ∀ q ∈ lpWires35_1_3, orbitChoiceFast tenOrbitShape35 lpAssume35_1 99 q := by decide +kernel
private theorem lpOrbitChunk35_1_4 : ∀ q ∈ lpWires35_1_4, orbitChoiceFast tenOrbitShape35 lpAssume35_1 99 q := by decide +kernel
private theorem lpOrbitChunk35_1_5 : ∀ q ∈ lpWires35_1_5, orbitChoiceFast tenOrbitShape35 lpAssume35_1 99 q := by decide +kernel
private theorem lpOrbitChunk35_1_6 : ∀ q ∈ lpWires35_1_6, orbitChoiceFast tenOrbitShape35 lpAssume35_1 99 q := by decide +kernel
private theorem lpOrbitChunk35_1_7 : ∀ q ∈ lpWires35_1_7, orbitChoiceFast tenOrbitShape35 lpAssume35_1 99 q := by decide +kernel
private theorem lpOrbitOk35_1_fast : ∀ q ∈ lpWires35_1, orbitChoiceFast tenOrbitShape35 lpAssume35_1 99 q := by
  intro q h
  simp only [lpWires35_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h
  · exact lpOrbitChunk35_1_0 _ h
  · exact lpOrbitChunk35_1_1 _ h
  · exact lpOrbitChunk35_1_2 _ h
  · exact lpOrbitChunk35_1_3 _ h
  · exact lpOrbitChunk35_1_4 _ h
  · exact lpOrbitChunk35_1_5 _ h
  · exact lpOrbitChunk35_1_6 _ h
  · exact lpOrbitChunk35_1_7 _ h

theorem lpOrbitOk35_1 : ∀ q ∈ lpWires35_1, orbitChoiceValid tenOrbitShape35 lpAssume35_1 99 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_1 99 q (by decide +kernel) (lpOrbitOk35_1_fast _ h)

end UnionClosedBoundary.FiniteMask
