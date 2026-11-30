import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk67_5_0 : ∀ q ∈ lpWires67_5_0, orbitChoiceFast tenOrbitShape67 lpAssume67_5 241 q := by decide +kernel
private theorem lpOrbitChunk67_5_1 : ∀ q ∈ lpWires67_5_1, orbitChoiceFast tenOrbitShape67 lpAssume67_5 241 q := by decide +kernel
private theorem lpOrbitChunk67_5_2 : ∀ q ∈ lpWires67_5_2, orbitChoiceFast tenOrbitShape67 lpAssume67_5 241 q := by decide +kernel
private theorem lpOrbitChunk67_5_3 : ∀ q ∈ lpWires67_5_3, orbitChoiceFast tenOrbitShape67 lpAssume67_5 241 q := by decide +kernel
private theorem lpOrbitChunk67_5_4 : ∀ q ∈ lpWires67_5_4, orbitChoiceFast tenOrbitShape67 lpAssume67_5 241 q := by decide +kernel
private theorem lpOrbitChunk67_5_5 : ∀ q ∈ lpWires67_5_5, orbitChoiceFast tenOrbitShape67 lpAssume67_5 241 q := by decide +kernel
private theorem lpOrbitOk67_5_fast : ∀ q ∈ lpWires67_5, orbitChoiceFast tenOrbitShape67 lpAssume67_5 241 q := by
  intro q h
  simp only [lpWires67_5,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact lpOrbitChunk67_5_0 _ h
  · exact lpOrbitChunk67_5_1 _ h
  · exact lpOrbitChunk67_5_2 _ h
  · exact lpOrbitChunk67_5_3 _ h
  · exact lpOrbitChunk67_5_4 _ h
  · exact lpOrbitChunk67_5_5 _ h

theorem lpOrbitOk67_5 : ∀ q ∈ lpWires67_5, orbitChoiceValid tenOrbitShape67 lpAssume67_5 241 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape67 lpAssume67_5 241 q (by decide +kernel) (lpOrbitOk67_5_fast _ h)

end UnionClosedBoundary.FiniteMask
