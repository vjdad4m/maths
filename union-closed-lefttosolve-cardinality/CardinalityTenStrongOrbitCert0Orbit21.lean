import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_21_0 : ∀ q ∈ lpWiress0_21_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_21 173 q := by decide +kernel
private theorem lpOrbitChunks0_21_1 : ∀ q ∈ lpWiress0_21_1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_21 173 q := by decide +kernel
private theorem lpOrbitChunks0_21_2 : ∀ q ∈ lpWiress0_21_2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_21 173 q := by decide +kernel
private theorem lpOrbitChunks0_21_3 : ∀ q ∈ lpWiress0_21_3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_21 173 q := by decide +kernel
private theorem lpOrbitChunks0_21_4 : ∀ q ∈ lpWiress0_21_4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_21 173 q := by decide +kernel
private theorem lpOrbitOks0_21_fast : ∀ q ∈ lpWiress0_21, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_21 173 q := by
  intro q h
  simp only [lpWiress0_21,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunks0_21_0 _ h
  · exact lpOrbitChunks0_21_1 _ h
  · exact lpOrbitChunks0_21_2 _ h
  · exact lpOrbitChunks0_21_3 _ h
  · exact lpOrbitChunks0_21_4 _ h

theorem lpOrbitOks0_21 : ∀ q ∈ lpWiress0_21, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_21 173 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_21 173 q (by decide +kernel) (lpOrbitOks0_21_fast _ h)

end UnionClosedBoundary.FiniteMask
