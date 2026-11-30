import CardinalityElevenFourTree18Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK18_1_0 : ∀ q∈elevenFourWires18_1_0, orbitChoiceFast elevenFourShape18 elevenFourFix18_1 1537 q := by decide +kernel

theorem elevenFourOrbitOK18_1 : ∀ q∈elevenFourWires18_1, orbitChoiceValid elevenFourShape18 elevenFourFix18_1 1537 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape18 elevenFourFix18_1 1537 q (by decide +kernel) (elevenFourOrbitOK18_1_0 q hq)

end UnionClosedBoundary.FiniteMask
