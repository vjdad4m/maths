import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_20_0 : ∀ q ∈ lpWiress0_20_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_20 421 q := by decide +kernel
private theorem lpOrbitChunks0_20_1 : ∀ q ∈ lpWiress0_20_1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_20 421 q := by decide +kernel
private theorem lpOrbitChunks0_20_2 : ∀ q ∈ lpWiress0_20_2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_20 421 q := by decide +kernel
private theorem lpOrbitChunks0_20_3 : ∀ q ∈ lpWiress0_20_3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_20 421 q := by decide +kernel
private theorem lpOrbitChunks0_20_4 : ∀ q ∈ lpWiress0_20_4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_20 421 q := by decide +kernel
private theorem lpOrbitOks0_20_fast : ∀ q ∈ lpWiress0_20, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_20 421 q := by
  intro q h
  simp only [lpWiress0_20,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunks0_20_0 _ h
  · exact lpOrbitChunks0_20_1 _ h
  · exact lpOrbitChunks0_20_2 _ h
  · exact lpOrbitChunks0_20_3 _ h
  · exact lpOrbitChunks0_20_4 _ h

theorem lpOrbitOks0_20 : ∀ q ∈ lpWiress0_20, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_20 421 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_20 421 q (by decide +kernel) (lpOrbitOks0_20_fast _ h)

end UnionClosedBoundary.FiniteMask
