import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_19_0 : ∀ q ∈ lpWiress0_19_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_19 165 q := by decide +kernel
private theorem lpOrbitChunks0_19_1 : ∀ q ∈ lpWiress0_19_1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_19 165 q := by decide +kernel
private theorem lpOrbitChunks0_19_2 : ∀ q ∈ lpWiress0_19_2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_19 165 q := by decide +kernel
private theorem lpOrbitChunks0_19_3 : ∀ q ∈ lpWiress0_19_3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_19 165 q := by decide +kernel
private theorem lpOrbitChunks0_19_4 : ∀ q ∈ lpWiress0_19_4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_19 165 q := by decide +kernel
private theorem lpOrbitOks0_19_fast : ∀ q ∈ lpWiress0_19, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_19 165 q := by
  intro q h
  simp only [lpWiress0_19,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunks0_19_0 _ h
  · exact lpOrbitChunks0_19_1 _ h
  · exact lpOrbitChunks0_19_2 _ h
  · exact lpOrbitChunks0_19_3 _ h
  · exact lpOrbitChunks0_19_4 _ h

theorem lpOrbitOks0_19 : ∀ q ∈ lpWiress0_19, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_19 165 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_19 165 q (by decide +kernel) (lpOrbitOks0_19_fast _ h)

end UnionClosedBoundary.FiniteMask
