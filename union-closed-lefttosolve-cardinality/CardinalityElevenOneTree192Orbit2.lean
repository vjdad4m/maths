import CardinalityElevenOneTree192Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK192_2_0 : ∀ q∈elevenOneWires192_2_0, orbitChoiceFast elevenOneShape192 elevenOneFix192_2 610 q := by decide +kernel

theorem elevenOneOrbitOK192_2 : ∀ q∈elevenOneWires192_2, orbitChoiceValid elevenOneShape192 elevenOneFix192_2 610 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape192 elevenOneFix192_2 610 q (by decide +kernel) (elevenOneOrbitOK192_2_0 q hq)

end UnionClosedBoundary.FiniteMask
