import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk8_11_0 : ∀ q ∈ lpWires8_11_0, orbitChoiceFast tenOrbitShape8 lpAssume8_11 281 q := by decide +kernel
private theorem lpOrbitChunk8_11_1 : ∀ q ∈ lpWires8_11_1, orbitChoiceFast tenOrbitShape8 lpAssume8_11 281 q := by decide +kernel
private theorem lpOrbitChunk8_11_2 : ∀ q ∈ lpWires8_11_2, orbitChoiceFast tenOrbitShape8 lpAssume8_11 281 q := by decide +kernel
private theorem lpOrbitOk8_11_fast : ∀ q ∈ lpWires8_11, orbitChoiceFast tenOrbitShape8 lpAssume8_11 281 q := by
  intro q h
  simp only [lpWires8_11,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk8_11_0 _ h
  · exact lpOrbitChunk8_11_1 _ h
  · exact lpOrbitChunk8_11_2 _ h

theorem lpOrbitOk8_11 : ∀ q ∈ lpWires8_11, orbitChoiceValid tenOrbitShape8 lpAssume8_11 281 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape8 lpAssume8_11 281 q (by decide +kernel) (lpOrbitOk8_11_fast _ h)

end UnionClosedBoundary.FiniteMask
