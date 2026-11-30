import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_13_0 : ∀ q ∈ lpWiress0_13_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_13 301 q := by decide +kernel
private theorem lpOrbitChunks0_13_1 : ∀ q ∈ lpWiress0_13_1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_13 301 q := by decide +kernel
private theorem lpOrbitChunks0_13_2 : ∀ q ∈ lpWiress0_13_2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_13 301 q := by decide +kernel
private theorem lpOrbitChunks0_13_3 : ∀ q ∈ lpWiress0_13_3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_13 301 q := by decide +kernel
private theorem lpOrbitChunks0_13_4 : ∀ q ∈ lpWiress0_13_4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_13 301 q := by decide +kernel
private theorem lpOrbitOks0_13_fast : ∀ q ∈ lpWiress0_13, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_13 301 q := by
  intro q h
  simp only [lpWiress0_13,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunks0_13_0 _ h
  · exact lpOrbitChunks0_13_1 _ h
  · exact lpOrbitChunks0_13_2 _ h
  · exact lpOrbitChunks0_13_3 _ h
  · exact lpOrbitChunks0_13_4 _ h

theorem lpOrbitOks0_13 : ∀ q ∈ lpWiress0_13, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_13 301 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_13 301 q (by decide +kernel) (lpOrbitOks0_13_fast _ h)

end UnionClosedBoundary.FiniteMask
