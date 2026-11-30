import CardinalityElevenTwoTree190Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK190_13_0 : ∀ q∈elevenTwoWires190_13_0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_13 352 q := by decide +kernel
private theorem elevenTwoOrbitOK190_13_1 : ∀ q∈elevenTwoWires190_13_1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_13 352 q := by decide +kernel
private theorem elevenTwoOrbitOK190_13Suffix0 : ∀ q∈elevenTwoWires190_13Suffix0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_13 352 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_13 352 q) elevenTwoWires190_13_0 elevenTwoWires190_13_1 elevenTwoOrbitOK190_13_0 elevenTwoOrbitOK190_13_1

theorem elevenTwoOrbitOK190_13 : ∀ q∈elevenTwoWires190_13, orbitChoiceValid elevenTwoShape190 elevenTwoFix190_13 352 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape190 elevenTwoFix190_13 352 q (by decide +kernel) (elevenTwoOrbitOK190_13Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
