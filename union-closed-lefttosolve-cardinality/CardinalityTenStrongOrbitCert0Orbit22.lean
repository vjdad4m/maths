import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_22_0 : ∀ q ∈ lpWiress0_22_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_22 389 q := by decide +kernel
private theorem lpOrbitChunks0_22_1 : ∀ q ∈ lpWiress0_22_1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_22 389 q := by decide +kernel
private theorem lpOrbitChunks0_22_2 : ∀ q ∈ lpWiress0_22_2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_22 389 q := by decide +kernel
private theorem lpOrbitOks0_22_fast : ∀ q ∈ lpWiress0_22, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_22 389 q := by
  intro q h
  simp only [lpWiress0_22,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunks0_22_0 _ h
  · exact lpOrbitChunks0_22_1 _ h
  · exact lpOrbitChunks0_22_2 _ h

theorem lpOrbitOks0_22 : ∀ q ∈ lpWiress0_22, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_22 389 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_22 389 q (by decide +kernel) (lpOrbitOks0_22_fast _ h)

end UnionClosedBoundary.FiniteMask
