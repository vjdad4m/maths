import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk67_29_0 : ∀ q ∈ lpWires67_29_0, orbitChoiceFast tenOrbitShape67 lpAssume67_29 147 q := by decide +kernel
private theorem lpOrbitChunk67_29_1 : ∀ q ∈ lpWires67_29_1, orbitChoiceFast tenOrbitShape67 lpAssume67_29 147 q := by decide +kernel
private theorem lpOrbitChunk67_29_2 : ∀ q ∈ lpWires67_29_2, orbitChoiceFast tenOrbitShape67 lpAssume67_29 147 q := by decide +kernel
private theorem lpOrbitOk67_29_fast : ∀ q ∈ lpWires67_29, orbitChoiceFast tenOrbitShape67 lpAssume67_29 147 q := by
  intro q h
  simp only [lpWires67_29,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk67_29_0 _ h
  · exact lpOrbitChunk67_29_1 _ h
  · exact lpOrbitChunk67_29_2 _ h

theorem lpOrbitOk67_29 : ∀ q ∈ lpWires67_29, orbitChoiceValid tenOrbitShape67 lpAssume67_29 147 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape67 lpAssume67_29 147 q (by decide +kernel) (lpOrbitOk67_29_fast _ h)

end UnionClosedBoundary.FiniteMask
