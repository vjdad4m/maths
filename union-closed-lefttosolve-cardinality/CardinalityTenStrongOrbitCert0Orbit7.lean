import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_7_0 : ∀ q ∈ lpWiress0_7_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_7 35 q := by decide +kernel
private theorem lpOrbitChunks0_7_1 : ∀ q ∈ lpWiress0_7_1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_7 35 q := by decide +kernel
private theorem lpOrbitChunks0_7_2 : ∀ q ∈ lpWiress0_7_2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_7 35 q := by decide +kernel
private theorem lpOrbitChunks0_7_3 : ∀ q ∈ lpWiress0_7_3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_7 35 q := by decide +kernel
private theorem lpOrbitChunks0_7_4 : ∀ q ∈ lpWiress0_7_4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_7 35 q := by decide +kernel
private theorem lpOrbitChunks0_7_5 : ∀ q ∈ lpWiress0_7_5, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_7 35 q := by decide +kernel
private theorem lpOrbitChunks0_7_6 : ∀ q ∈ lpWiress0_7_6, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_7 35 q := by decide +kernel
private theorem lpOrbitOks0_7_fast : ∀ q ∈ lpWiress0_7, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_7 35 q := by
  intro q h
  simp only [lpWiress0_7,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h
  · exact lpOrbitChunks0_7_0 _ h
  · exact lpOrbitChunks0_7_1 _ h
  · exact lpOrbitChunks0_7_2 _ h
  · exact lpOrbitChunks0_7_3 _ h
  · exact lpOrbitChunks0_7_4 _ h
  · exact lpOrbitChunks0_7_5 _ h
  · exact lpOrbitChunks0_7_6 _ h

theorem lpOrbitOks0_7 : ∀ q ∈ lpWiress0_7, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_7 35 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_7 35 q (by decide +kernel) (lpOrbitOks0_7_fast _ h)

end UnionClosedBoundary.FiniteMask
