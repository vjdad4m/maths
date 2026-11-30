import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk3_1_0 : ∀ q ∈ lpWires3_1_0, orbitChoiceFast tenOrbitShape3 lpAssume3_1 263 q := by decide +kernel
private theorem lpOrbitChunk3_1_1 : ∀ q ∈ lpWires3_1_1, orbitChoiceFast tenOrbitShape3 lpAssume3_1 263 q := by decide +kernel
private theorem lpOrbitChunk3_1_2 : ∀ q ∈ lpWires3_1_2, orbitChoiceFast tenOrbitShape3 lpAssume3_1 263 q := by decide +kernel
private theorem lpOrbitChunk3_1_3 : ∀ q ∈ lpWires3_1_3, orbitChoiceFast tenOrbitShape3 lpAssume3_1 263 q := by decide +kernel
private theorem lpOrbitChunk3_1_4 : ∀ q ∈ lpWires3_1_4, orbitChoiceFast tenOrbitShape3 lpAssume3_1 263 q := by decide +kernel
private theorem lpOrbitChunk3_1_5 : ∀ q ∈ lpWires3_1_5, orbitChoiceFast tenOrbitShape3 lpAssume3_1 263 q := by decide +kernel
private theorem lpOrbitChunk3_1_6 : ∀ q ∈ lpWires3_1_6, orbitChoiceFast tenOrbitShape3 lpAssume3_1 263 q := by decide +kernel
private theorem lpOrbitChunk3_1_7 : ∀ q ∈ lpWires3_1_7, orbitChoiceFast tenOrbitShape3 lpAssume3_1 263 q := by decide +kernel
private theorem lpOrbitChunk3_1_8 : ∀ q ∈ lpWires3_1_8, orbitChoiceFast tenOrbitShape3 lpAssume3_1 263 q := by decide +kernel
private theorem lpOrbitOk3_1_fast : ∀ q ∈ lpWires3_1, orbitChoiceFast tenOrbitShape3 lpAssume3_1 263 q := by
  intro q h
  simp only [lpWires3_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h
  · exact lpOrbitChunk3_1_0 _ h
  · exact lpOrbitChunk3_1_1 _ h
  · exact lpOrbitChunk3_1_2 _ h
  · exact lpOrbitChunk3_1_3 _ h
  · exact lpOrbitChunk3_1_4 _ h
  · exact lpOrbitChunk3_1_5 _ h
  · exact lpOrbitChunk3_1_6 _ h
  · exact lpOrbitChunk3_1_7 _ h
  · exact lpOrbitChunk3_1_8 _ h

theorem lpOrbitOk3_1 : ∀ q ∈ lpWires3_1, orbitChoiceValid tenOrbitShape3 lpAssume3_1 263 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape3 lpAssume3_1 263 q (by decide +kernel) (lpOrbitOk3_1_fast _ h)

end UnionClosedBoundary.FiniteMask
