import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk3_3_0 : ∀ q ∈ lpWires3_3_0, orbitChoiceFast tenOrbitShape3 lpAssume3_3 259 q := by decide +kernel
private theorem lpOrbitChunk3_3_1 : ∀ q ∈ lpWires3_3_1, orbitChoiceFast tenOrbitShape3 lpAssume3_3 259 q := by decide +kernel
private theorem lpOrbitChunk3_3_2 : ∀ q ∈ lpWires3_3_2, orbitChoiceFast tenOrbitShape3 lpAssume3_3 259 q := by decide +kernel
private theorem lpOrbitChunk3_3_3 : ∀ q ∈ lpWires3_3_3, orbitChoiceFast tenOrbitShape3 lpAssume3_3 259 q := by decide +kernel
private theorem lpOrbitChunk3_3_4 : ∀ q ∈ lpWires3_3_4, orbitChoiceFast tenOrbitShape3 lpAssume3_3 259 q := by decide +kernel
private theorem lpOrbitChunk3_3_5 : ∀ q ∈ lpWires3_3_5, orbitChoiceFast tenOrbitShape3 lpAssume3_3 259 q := by decide +kernel
private theorem lpOrbitOk3_3_fast : ∀ q ∈ lpWires3_3, orbitChoiceFast tenOrbitShape3 lpAssume3_3 259 q := by
  intro q h
  simp only [lpWires3_3,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact lpOrbitChunk3_3_0 _ h
  · exact lpOrbitChunk3_3_1 _ h
  · exact lpOrbitChunk3_3_2 _ h
  · exact lpOrbitChunk3_3_3 _ h
  · exact lpOrbitChunk3_3_4 _ h
  · exact lpOrbitChunk3_3_5 _ h

theorem lpOrbitOk3_3 : ∀ q ∈ lpWires3_3, orbitChoiceValid tenOrbitShape3 lpAssume3_3 259 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape3 lpAssume3_3 259 q (by decide +kernel) (lpOrbitOk3_3_fast _ h)

end UnionClosedBoundary.FiniteMask
