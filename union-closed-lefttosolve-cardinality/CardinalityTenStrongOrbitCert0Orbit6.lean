import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_6_0 : ∀ q ∈ lpWiress0_6_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_6 97 q := by decide +kernel
private theorem lpOrbitChunks0_6_1 : ∀ q ∈ lpWiress0_6_1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_6 97 q := by decide +kernel
private theorem lpOrbitChunks0_6_2 : ∀ q ∈ lpWiress0_6_2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_6 97 q := by decide +kernel
private theorem lpOrbitChunks0_6_3 : ∀ q ∈ lpWiress0_6_3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_6 97 q := by decide +kernel
private theorem lpOrbitChunks0_6_4 : ∀ q ∈ lpWiress0_6_4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_6 97 q := by decide +kernel
private theorem lpOrbitChunks0_6_5 : ∀ q ∈ lpWiress0_6_5, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_6 97 q := by decide +kernel
private theorem lpOrbitChunks0_6_6 : ∀ q ∈ lpWiress0_6_6, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_6 97 q := by decide +kernel
private theorem lpOrbitOks0_6_fast : ∀ q ∈ lpWiress0_6, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_6 97 q := by
  intro q h
  simp only [lpWiress0_6,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h
  · exact lpOrbitChunks0_6_0 _ h
  · exact lpOrbitChunks0_6_1 _ h
  · exact lpOrbitChunks0_6_2 _ h
  · exact lpOrbitChunks0_6_3 _ h
  · exact lpOrbitChunks0_6_4 _ h
  · exact lpOrbitChunks0_6_5 _ h
  · exact lpOrbitChunks0_6_6 _ h

theorem lpOrbitOks0_6 : ∀ q ∈ lpWiress0_6, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_6 97 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_6 97 q (by decide +kernel) (lpOrbitOks0_6_fast _ h)

end UnionClosedBoundary.FiniteMask
