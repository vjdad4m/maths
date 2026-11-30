import CardinalityElevenTwoTree169Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK169_1_0 : ∀ q∈elevenTwoWires169_1_0, orbitChoiceFast elevenTwoShape169 elevenTwoFix169_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK169_1_1 : ∀ q∈elevenTwoWires169_1_1, orbitChoiceFast elevenTwoShape169 elevenTwoFix169_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK169_1Suffix0 : ∀ q∈elevenTwoWires169_1Suffix0, orbitChoiceFast elevenTwoShape169 elevenTwoFix169_1 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape169 elevenTwoFix169_1 56 q) elevenTwoWires169_1_0 elevenTwoWires169_1_1 elevenTwoOrbitOK169_1_0 elevenTwoOrbitOK169_1_1

theorem elevenTwoOrbitOK169_1 : ∀ q∈elevenTwoWires169_1, orbitChoiceValid elevenTwoShape169 elevenTwoFix169_1 56 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape169 elevenTwoFix169_1 56 q (by decide +kernel) (elevenTwoOrbitOK169_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
