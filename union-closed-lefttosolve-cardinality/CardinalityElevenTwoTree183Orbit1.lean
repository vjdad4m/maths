import CardinalityElevenTwoTree183Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK183_1_0 : ∀ q∈elevenTwoWires183_1_0, orbitChoiceFast elevenTwoShape183 elevenTwoFix183_1 50 q := by decide +kernel
private theorem elevenTwoOrbitOK183_1_1 : ∀ q∈elevenTwoWires183_1_1, orbitChoiceFast elevenTwoShape183 elevenTwoFix183_1 50 q := by decide +kernel
private theorem elevenTwoOrbitOK183_1Suffix0 : ∀ q∈elevenTwoWires183_1Suffix0, orbitChoiceFast elevenTwoShape183 elevenTwoFix183_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape183 elevenTwoFix183_1 50 q) elevenTwoWires183_1_0 elevenTwoWires183_1_1 elevenTwoOrbitOK183_1_0 elevenTwoOrbitOK183_1_1

theorem elevenTwoOrbitOK183_1 : ∀ q∈elevenTwoWires183_1, orbitChoiceValid elevenTwoShape183 elevenTwoFix183_1 50 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape183 elevenTwoFix183_1 50 q (by decide +kernel) (elevenTwoOrbitOK183_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
