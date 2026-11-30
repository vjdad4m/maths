import CardinalityElevenTwoTree190Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK190_9_0 : ∀ q∈elevenTwoWires190_9_0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_9 292 q := by decide +kernel
private theorem elevenTwoOrbitOK190_9_1 : ∀ q∈elevenTwoWires190_9_1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_9 292 q := by decide +kernel
private theorem elevenTwoOrbitOK190_9_2 : ∀ q∈elevenTwoWires190_9_2, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_9 292 q := by decide +kernel
private theorem elevenTwoOrbitOK190_9Suffix1 : ∀ q∈elevenTwoWires190_9Suffix1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_9 292 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_9 292 q) elevenTwoWires190_9_1 elevenTwoWires190_9_2 elevenTwoOrbitOK190_9_1 elevenTwoOrbitOK190_9_2
private theorem elevenTwoOrbitOK190_9Suffix0 : ∀ q∈elevenTwoWires190_9Suffix0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_9 292 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_9 292 q) elevenTwoWires190_9_0 elevenTwoWires190_9Suffix1 elevenTwoOrbitOK190_9_0 elevenTwoOrbitOK190_9Suffix1

theorem elevenTwoOrbitOK190_9 : ∀ q∈elevenTwoWires190_9, orbitChoiceValid elevenTwoShape190 elevenTwoFix190_9 292 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape190 elevenTwoFix190_9 292 q (by decide +kernel) (elevenTwoOrbitOK190_9Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
