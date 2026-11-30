import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk3_12_0 : ∀ q ∈ lpWires3_12_0, orbitChoiceFast tenOrbitShape3 lpAssume3_12 537 q := by decide +kernel
private theorem lpOrbitChunk3_12_1 : ∀ q ∈ lpWires3_12_1, orbitChoiceFast tenOrbitShape3 lpAssume3_12 537 q := by decide +kernel
private theorem lpOrbitChunk3_12_2 : ∀ q ∈ lpWires3_12_2, orbitChoiceFast tenOrbitShape3 lpAssume3_12 537 q := by decide +kernel
private theorem lpOrbitOk3_12_fast : ∀ q ∈ lpWires3_12, orbitChoiceFast tenOrbitShape3 lpAssume3_12 537 q := by
  intro q h
  simp only [lpWires3_12,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk3_12_0 _ h
  · exact lpOrbitChunk3_12_1 _ h
  · exact lpOrbitChunk3_12_2 _ h

theorem lpOrbitOk3_12 : ∀ q ∈ lpWires3_12, orbitChoiceValid tenOrbitShape3 lpAssume3_12 537 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape3 lpAssume3_12 537 q (by decide +kernel) (lpOrbitOk3_12_fast _ h)

end UnionClosedBoundary.FiniteMask
