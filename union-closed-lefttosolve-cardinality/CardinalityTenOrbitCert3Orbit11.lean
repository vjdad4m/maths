import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk3_11_0 : ∀ q ∈ lpWires3_11_0, orbitChoiceFast tenOrbitShape3 lpAssume3_11 25 q := by decide +kernel
private theorem lpOrbitChunk3_11_1 : ∀ q ∈ lpWires3_11_1, orbitChoiceFast tenOrbitShape3 lpAssume3_11 25 q := by decide +kernel
private theorem lpOrbitChunk3_11_2 : ∀ q ∈ lpWires3_11_2, orbitChoiceFast tenOrbitShape3 lpAssume3_11 25 q := by decide +kernel
private theorem lpOrbitOk3_11_fast : ∀ q ∈ lpWires3_11, orbitChoiceFast tenOrbitShape3 lpAssume3_11 25 q := by
  intro q h
  simp only [lpWires3_11,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk3_11_0 _ h
  · exact lpOrbitChunk3_11_1 _ h
  · exact lpOrbitChunk3_11_2 _ h

theorem lpOrbitOk3_11 : ∀ q ∈ lpWires3_11, orbitChoiceValid tenOrbitShape3 lpAssume3_11 25 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape3 lpAssume3_11 25 q (by decide +kernel) (lpOrbitOk3_11_fast _ h)

end UnionClosedBoundary.FiniteMask
