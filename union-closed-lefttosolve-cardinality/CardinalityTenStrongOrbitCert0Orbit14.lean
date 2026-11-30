import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_14_0 : ∀ q ∈ lpWiress0_14_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_14 37 q := by decide +kernel
private theorem lpOrbitChunks0_14_1 : ∀ q ∈ lpWiress0_14_1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_14 37 q := by decide +kernel
private theorem lpOrbitChunks0_14_2 : ∀ q ∈ lpWiress0_14_2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_14 37 q := by decide +kernel
private theorem lpOrbitOks0_14_fast : ∀ q ∈ lpWiress0_14, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_14 37 q := by
  intro q h
  simp only [lpWiress0_14,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunks0_14_0 _ h
  · exact lpOrbitChunks0_14_1 _ h
  · exact lpOrbitChunks0_14_2 _ h

theorem lpOrbitOks0_14 : ∀ q ∈ lpWiress0_14, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_14 37 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_14 37 q (by decide +kernel) (lpOrbitOks0_14_fast _ h)

end UnionClosedBoundary.FiniteMask
