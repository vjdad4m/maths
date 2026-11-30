import CardinalityElevenTwoTree169Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK169_2_0 : ∀ q∈elevenTwoWires169_2_0, orbitChoiceFast elevenTwoShape169 elevenTwoFix169_2 1048 q := by decide +kernel
private theorem elevenTwoOrbitOK169_2_1 : ∀ q∈elevenTwoWires169_2_1, orbitChoiceFast elevenTwoShape169 elevenTwoFix169_2 1048 q := by decide +kernel
private theorem elevenTwoOrbitOK169_2Suffix0 : ∀ q∈elevenTwoWires169_2Suffix0, orbitChoiceFast elevenTwoShape169 elevenTwoFix169_2 1048 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape169 elevenTwoFix169_2 1048 q) elevenTwoWires169_2_0 elevenTwoWires169_2_1 elevenTwoOrbitOK169_2_0 elevenTwoOrbitOK169_2_1

theorem elevenTwoOrbitOK169_2 : ∀ q∈elevenTwoWires169_2, orbitChoiceValid elevenTwoShape169 elevenTwoFix169_2 1048 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape169 elevenTwoFix169_2 1048 q (by decide +kernel) (elevenTwoOrbitOK169_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
