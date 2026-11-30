import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk67_15_0 : ∀ q ∈ lpWires67_15_0, orbitChoiceFast tenOrbitShape67 lpAssume67_15 405 q := by decide +kernel
private theorem lpOrbitChunk67_15_1 : ∀ q ∈ lpWires67_15_1, orbitChoiceFast tenOrbitShape67 lpAssume67_15 405 q := by decide +kernel
private theorem lpOrbitChunk67_15_2 : ∀ q ∈ lpWires67_15_2, orbitChoiceFast tenOrbitShape67 lpAssume67_15 405 q := by decide +kernel
private theorem lpOrbitOk67_15_fast : ∀ q ∈ lpWires67_15, orbitChoiceFast tenOrbitShape67 lpAssume67_15 405 q := by
  intro q h
  simp only [lpWires67_15,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk67_15_0 _ h
  · exact lpOrbitChunk67_15_1 _ h
  · exact lpOrbitChunk67_15_2 _ h

theorem lpOrbitOk67_15 : ∀ q ∈ lpWires67_15, orbitChoiceValid tenOrbitShape67 lpAssume67_15 405 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape67 lpAssume67_15 405 q (by decide +kernel) (lpOrbitOk67_15_fast _ h)

end UnionClosedBoundary.FiniteMask
