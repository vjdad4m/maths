import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk3_2_0 : ∀ q ∈ lpWires3_2_0, orbitChoiceFast tenOrbitShape3 lpAssume3_2 271 q := by decide +kernel
private theorem lpOrbitChunk3_2_1 : ∀ q ∈ lpWires3_2_1, orbitChoiceFast tenOrbitShape3 lpAssume3_2 271 q := by decide +kernel
private theorem lpOrbitChunk3_2_2 : ∀ q ∈ lpWires3_2_2, orbitChoiceFast tenOrbitShape3 lpAssume3_2 271 q := by decide +kernel
private theorem lpOrbitChunk3_2_3 : ∀ q ∈ lpWires3_2_3, orbitChoiceFast tenOrbitShape3 lpAssume3_2 271 q := by decide +kernel
private theorem lpOrbitChunk3_2_4 : ∀ q ∈ lpWires3_2_4, orbitChoiceFast tenOrbitShape3 lpAssume3_2 271 q := by decide +kernel
private theorem lpOrbitChunk3_2_5 : ∀ q ∈ lpWires3_2_5, orbitChoiceFast tenOrbitShape3 lpAssume3_2 271 q := by decide +kernel
private theorem lpOrbitChunk3_2_6 : ∀ q ∈ lpWires3_2_6, orbitChoiceFast tenOrbitShape3 lpAssume3_2 271 q := by decide +kernel
private theorem lpOrbitChunk3_2_7 : ∀ q ∈ lpWires3_2_7, orbitChoiceFast tenOrbitShape3 lpAssume3_2 271 q := by decide +kernel
private theorem lpOrbitChunk3_2_8 : ∀ q ∈ lpWires3_2_8, orbitChoiceFast tenOrbitShape3 lpAssume3_2 271 q := by decide +kernel
private theorem lpOrbitOk3_2_fast : ∀ q ∈ lpWires3_2, orbitChoiceFast tenOrbitShape3 lpAssume3_2 271 q := by
  intro q h
  simp only [lpWires3_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h
  · exact lpOrbitChunk3_2_0 _ h
  · exact lpOrbitChunk3_2_1 _ h
  · exact lpOrbitChunk3_2_2 _ h
  · exact lpOrbitChunk3_2_3 _ h
  · exact lpOrbitChunk3_2_4 _ h
  · exact lpOrbitChunk3_2_5 _ h
  · exact lpOrbitChunk3_2_6 _ h
  · exact lpOrbitChunk3_2_7 _ h
  · exact lpOrbitChunk3_2_8 _ h

theorem lpOrbitOk3_2 : ∀ q ∈ lpWires3_2, orbitChoiceValid tenOrbitShape3 lpAssume3_2 271 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape3 lpAssume3_2 271 q (by decide +kernel) (lpOrbitOk3_2_fast _ h)

end UnionClosedBoundary.FiniteMask
