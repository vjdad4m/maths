import CardinalityElevenOneTree6Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK6_2_0 : ∀ q∈elevenOneWires6_2_0, orbitChoiceFast elevenOneShape6 elevenOneFix6_2 390 q := by decide +kernel

theorem elevenOneOrbitOK6_2 : ∀ q∈elevenOneWires6_2, orbitChoiceValid elevenOneShape6 elevenOneFix6_2 390 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape6 elevenOneFix6_2 390 q (by decide +kernel) (elevenOneOrbitOK6_2_0 q hq)

end UnionClosedBoundary.FiniteMask
