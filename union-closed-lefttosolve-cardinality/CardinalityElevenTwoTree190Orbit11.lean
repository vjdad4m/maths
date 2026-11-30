import CardinalityElevenTwoTree190Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK190_11_0 : ∀ q∈elevenTwoWires190_11_0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_11 800 q := by decide +kernel
private theorem elevenTwoOrbitOK190_11_1 : ∀ q∈elevenTwoWires190_11_1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_11 800 q := by decide +kernel
private theorem elevenTwoOrbitOK190_11Suffix0 : ∀ q∈elevenTwoWires190_11Suffix0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_11 800 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_11 800 q) elevenTwoWires190_11_0 elevenTwoWires190_11_1 elevenTwoOrbitOK190_11_0 elevenTwoOrbitOK190_11_1

theorem elevenTwoOrbitOK190_11 : ∀ q∈elevenTwoWires190_11, orbitChoiceValid elevenTwoShape190 elevenTwoFix190_11 800 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape190 elevenTwoFix190_11 800 q (by decide +kernel) (elevenTwoOrbitOK190_11Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
