import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk67_18_0 : ∀ q ∈ lpWires67_18_0, orbitChoiceFast tenOrbitShape67 lpAssume67_18 176 q := by decide +kernel
private theorem lpOrbitChunk67_18_1 : ∀ q ∈ lpWires67_18_1, orbitChoiceFast tenOrbitShape67 lpAssume67_18 176 q := by decide +kernel
private theorem lpOrbitOk67_18_fast : ∀ q ∈ lpWires67_18, orbitChoiceFast tenOrbitShape67 lpAssume67_18 176 q := by
  intro q h
  simp only [lpWires67_18,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk67_18_0 _ h
  · exact lpOrbitChunk67_18_1 _ h

theorem lpOrbitOk67_18 : ∀ q ∈ lpWires67_18, orbitChoiceValid tenOrbitShape67 lpAssume67_18 176 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape67 lpAssume67_18 176 q (by decide +kernel) (lpOrbitOk67_18_fast _ h)

end UnionClosedBoundary.FiniteMask
