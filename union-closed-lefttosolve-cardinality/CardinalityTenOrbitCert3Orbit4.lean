import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk3_4_0 : ∀ q ∈ lpWires3_4_0, orbitChoiceFast tenOrbitShape3 lpAssume3_4 7 q := by decide +kernel
private theorem lpOrbitChunk3_4_1 : ∀ q ∈ lpWires3_4_1, orbitChoiceFast tenOrbitShape3 lpAssume3_4 7 q := by decide +kernel
private theorem lpOrbitChunk3_4_2 : ∀ q ∈ lpWires3_4_2, orbitChoiceFast tenOrbitShape3 lpAssume3_4 7 q := by decide +kernel
private theorem lpOrbitChunk3_4_3 : ∀ q ∈ lpWires3_4_3, orbitChoiceFast tenOrbitShape3 lpAssume3_4 7 q := by decide +kernel
private theorem lpOrbitChunk3_4_4 : ∀ q ∈ lpWires3_4_4, orbitChoiceFast tenOrbitShape3 lpAssume3_4 7 q := by decide +kernel
private theorem lpOrbitOk3_4_fast : ∀ q ∈ lpWires3_4, orbitChoiceFast tenOrbitShape3 lpAssume3_4 7 q := by
  intro q h
  simp only [lpWires3_4,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk3_4_0 _ h
  · exact lpOrbitChunk3_4_1 _ h
  · exact lpOrbitChunk3_4_2 _ h
  · exact lpOrbitChunk3_4_3 _ h
  · exact lpOrbitChunk3_4_4 _ h

theorem lpOrbitOk3_4 : ∀ q ∈ lpWires3_4, orbitChoiceValid tenOrbitShape3 lpAssume3_4 7 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape3 lpAssume3_4 7 q (by decide +kernel) (lpOrbitOk3_4_fast _ h)

end UnionClosedBoundary.FiniteMask
