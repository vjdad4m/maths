import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk2_1_0 : ∀ q ∈ lpWires2_1_0, orbitChoiceFast tenOrbitShape2 lpAssume2_1 15 q := by decide +kernel
private theorem lpOrbitChunk2_1_1 : ∀ q ∈ lpWires2_1_1, orbitChoiceFast tenOrbitShape2 lpAssume2_1 15 q := by decide +kernel
private theorem lpOrbitChunk2_1_2 : ∀ q ∈ lpWires2_1_2, orbitChoiceFast tenOrbitShape2 lpAssume2_1 15 q := by decide +kernel
private theorem lpOrbitChunk2_1_3 : ∀ q ∈ lpWires2_1_3, orbitChoiceFast tenOrbitShape2 lpAssume2_1 15 q := by decide +kernel
private theorem lpOrbitChunk2_1_4 : ∀ q ∈ lpWires2_1_4, orbitChoiceFast tenOrbitShape2 lpAssume2_1 15 q := by decide +kernel
private theorem lpOrbitChunk2_1_5 : ∀ q ∈ lpWires2_1_5, orbitChoiceFast tenOrbitShape2 lpAssume2_1 15 q := by decide +kernel
private theorem lpOrbitChunk2_1_6 : ∀ q ∈ lpWires2_1_6, orbitChoiceFast tenOrbitShape2 lpAssume2_1 15 q := by decide +kernel
private theorem lpOrbitChunk2_1_7 : ∀ q ∈ lpWires2_1_7, orbitChoiceFast tenOrbitShape2 lpAssume2_1 15 q := by decide +kernel
private theorem lpOrbitChunk2_1_8 : ∀ q ∈ lpWires2_1_8, orbitChoiceFast tenOrbitShape2 lpAssume2_1 15 q := by decide +kernel
private theorem lpOrbitOk2_1_fast : ∀ q ∈ lpWires2_1, orbitChoiceFast tenOrbitShape2 lpAssume2_1 15 q := by
  intro q h
  simp only [lpWires2_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h
  · exact lpOrbitChunk2_1_0 _ h
  · exact lpOrbitChunk2_1_1 _ h
  · exact lpOrbitChunk2_1_2 _ h
  · exact lpOrbitChunk2_1_3 _ h
  · exact lpOrbitChunk2_1_4 _ h
  · exact lpOrbitChunk2_1_5 _ h
  · exact lpOrbitChunk2_1_6 _ h
  · exact lpOrbitChunk2_1_7 _ h
  · exact lpOrbitChunk2_1_8 _ h

theorem lpOrbitOk2_1 : ∀ q ∈ lpWires2_1, orbitChoiceValid tenOrbitShape2 lpAssume2_1 15 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape2 lpAssume2_1 15 q (by decide +kernel) (lpOrbitOk2_1_fast _ h)

end UnionClosedBoundary.FiniteMask
