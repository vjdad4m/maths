import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_12_0 : ∀ q ∈ lpWiress0_12_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_12 357 q := by decide +kernel
private theorem lpOrbitChunks0_12_1 : ∀ q ∈ lpWiress0_12_1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_12 357 q := by decide +kernel
private theorem lpOrbitChunks0_12_2 : ∀ q ∈ lpWiress0_12_2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_12 357 q := by decide +kernel
private theorem lpOrbitChunks0_12_3 : ∀ q ∈ lpWiress0_12_3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_12 357 q := by decide +kernel
private theorem lpOrbitChunks0_12_4 : ∀ q ∈ lpWiress0_12_4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_12 357 q := by decide +kernel
private theorem lpOrbitOks0_12_fast : ∀ q ∈ lpWiress0_12, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_12 357 q := by
  intro q h
  simp only [lpWiress0_12,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunks0_12_0 _ h
  · exact lpOrbitChunks0_12_1 _ h
  · exact lpOrbitChunks0_12_2 _ h
  · exact lpOrbitChunks0_12_3 _ h
  · exact lpOrbitChunks0_12_4 _ h

theorem lpOrbitOks0_12 : ∀ q ∈ lpWiress0_12, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_12 357 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_12 357 q (by decide +kernel) (lpOrbitOks0_12_fast _ h)

end UnionClosedBoundary.FiniteMask
