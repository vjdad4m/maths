import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk67_4_0 : ∀ q ∈ lpWires67_4_0, orbitChoiceFast tenOrbitShape67 lpAssume67_4 51 q := by decide +kernel
private theorem lpOrbitChunk67_4_1 : ∀ q ∈ lpWires67_4_1, orbitChoiceFast tenOrbitShape67 lpAssume67_4 51 q := by decide +kernel
private theorem lpOrbitChunk67_4_2 : ∀ q ∈ lpWires67_4_2, orbitChoiceFast tenOrbitShape67 lpAssume67_4 51 q := by decide +kernel
private theorem lpOrbitChunk67_4_3 : ∀ q ∈ lpWires67_4_3, orbitChoiceFast tenOrbitShape67 lpAssume67_4 51 q := by decide +kernel
private theorem lpOrbitChunk67_4_4 : ∀ q ∈ lpWires67_4_4, orbitChoiceFast tenOrbitShape67 lpAssume67_4 51 q := by decide +kernel
private theorem lpOrbitChunk67_4_5 : ∀ q ∈ lpWires67_4_5, orbitChoiceFast tenOrbitShape67 lpAssume67_4 51 q := by decide +kernel
private theorem lpOrbitOk67_4_fast : ∀ q ∈ lpWires67_4, orbitChoiceFast tenOrbitShape67 lpAssume67_4 51 q := by
  intro q h
  simp only [lpWires67_4,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact lpOrbitChunk67_4_0 _ h
  · exact lpOrbitChunk67_4_1 _ h
  · exact lpOrbitChunk67_4_2 _ h
  · exact lpOrbitChunk67_4_3 _ h
  · exact lpOrbitChunk67_4_4 _ h
  · exact lpOrbitChunk67_4_5 _ h

theorem lpOrbitOk67_4 : ∀ q ∈ lpWires67_4, orbitChoiceValid tenOrbitShape67 lpAssume67_4 51 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape67 lpAssume67_4 51 q (by decide +kernel) (lpOrbitOk67_4_fast _ h)

end UnionClosedBoundary.FiniteMask
