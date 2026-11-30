import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_2_0 : ∀ q ∈ lpWires35_2_0, orbitChoiceFast tenOrbitShape35 lpAssume35_2 227 q := by decide +kernel
private theorem lpOrbitChunk35_2_1 : ∀ q ∈ lpWires35_2_1, orbitChoiceFast tenOrbitShape35 lpAssume35_2 227 q := by decide +kernel
private theorem lpOrbitChunk35_2_2 : ∀ q ∈ lpWires35_2_2, orbitChoiceFast tenOrbitShape35 lpAssume35_2 227 q := by decide +kernel
private theorem lpOrbitChunk35_2_3 : ∀ q ∈ lpWires35_2_3, orbitChoiceFast tenOrbitShape35 lpAssume35_2 227 q := by decide +kernel
private theorem lpOrbitChunk35_2_4 : ∀ q ∈ lpWires35_2_4, orbitChoiceFast tenOrbitShape35 lpAssume35_2 227 q := by decide +kernel
private theorem lpOrbitChunk35_2_5 : ∀ q ∈ lpWires35_2_5, orbitChoiceFast tenOrbitShape35 lpAssume35_2 227 q := by decide +kernel
private theorem lpOrbitChunk35_2_6 : ∀ q ∈ lpWires35_2_6, orbitChoiceFast tenOrbitShape35 lpAssume35_2 227 q := by decide +kernel
private theorem lpOrbitChunk35_2_7 : ∀ q ∈ lpWires35_2_7, orbitChoiceFast tenOrbitShape35 lpAssume35_2 227 q := by decide +kernel
private theorem lpOrbitOk35_2_fast : ∀ q ∈ lpWires35_2, orbitChoiceFast tenOrbitShape35 lpAssume35_2 227 q := by
  intro q h
  simp only [lpWires35_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h
  · exact lpOrbitChunk35_2_0 _ h
  · exact lpOrbitChunk35_2_1 _ h
  · exact lpOrbitChunk35_2_2 _ h
  · exact lpOrbitChunk35_2_3 _ h
  · exact lpOrbitChunk35_2_4 _ h
  · exact lpOrbitChunk35_2_5 _ h
  · exact lpOrbitChunk35_2_6 _ h
  · exact lpOrbitChunk35_2_7 _ h

theorem lpOrbitOk35_2 : ∀ q ∈ lpWires35_2, orbitChoiceValid tenOrbitShape35 lpAssume35_2 227 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_2 227 q (by decide +kernel) (lpOrbitOk35_2_fast _ h)

end UnionClosedBoundary.FiniteMask
