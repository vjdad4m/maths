import CardinalityElevenTwoTree190Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK190_12_0 : ∀ q∈elevenTwoWires190_12_0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_12 356 q := by decide +kernel
private theorem elevenTwoOrbitOK190_12_1 : ∀ q∈elevenTwoWires190_12_1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_12 356 q := by decide +kernel
private theorem elevenTwoOrbitOK190_12_2 : ∀ q∈elevenTwoWires190_12_2, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_12 356 q := by decide +kernel
private theorem elevenTwoOrbitOK190_12Suffix1 : ∀ q∈elevenTwoWires190_12Suffix1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_12 356 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_12 356 q) elevenTwoWires190_12_1 elevenTwoWires190_12_2 elevenTwoOrbitOK190_12_1 elevenTwoOrbitOK190_12_2
private theorem elevenTwoOrbitOK190_12Suffix0 : ∀ q∈elevenTwoWires190_12Suffix0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_12 356 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_12 356 q) elevenTwoWires190_12_0 elevenTwoWires190_12Suffix1 elevenTwoOrbitOK190_12_0 elevenTwoOrbitOK190_12Suffix1

theorem elevenTwoOrbitOK190_12 : ∀ q∈elevenTwoWires190_12, orbitChoiceValid elevenTwoShape190 elevenTwoFix190_12 356 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape190 elevenTwoFix190_12 356 q (by decide +kernel) (elevenTwoOrbitOK190_12Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
