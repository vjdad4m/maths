import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk67_27_0 : ∀ q ∈ lpWires67_27_0, orbitChoiceFast tenOrbitShape67 lpAssume67_27 146 q := by decide +kernel
private theorem lpOrbitChunk67_27_1 : ∀ q ∈ lpWires67_27_1, orbitChoiceFast tenOrbitShape67 lpAssume67_27 146 q := by decide +kernel
private theorem lpOrbitChunk67_27_2 : ∀ q ∈ lpWires67_27_2, orbitChoiceFast tenOrbitShape67 lpAssume67_27 146 q := by decide +kernel
private theorem lpOrbitOk67_27_fast : ∀ q ∈ lpWires67_27, orbitChoiceFast tenOrbitShape67 lpAssume67_27 146 q := by
  intro q h
  simp only [lpWires67_27,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk67_27_0 _ h
  · exact lpOrbitChunk67_27_1 _ h
  · exact lpOrbitChunk67_27_2 _ h

theorem lpOrbitOk67_27 : ∀ q ∈ lpWires67_27, orbitChoiceValid tenOrbitShape67 lpAssume67_27 146 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape67 lpAssume67_27 146 q (by decide +kernel) (lpOrbitOk67_27_fast _ h)

end UnionClosedBoundary.FiniteMask
