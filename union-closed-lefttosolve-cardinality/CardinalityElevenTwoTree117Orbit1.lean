import CardinalityElevenTwoTree117Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK117_1_0 : ∀ q∈elevenTwoWires117_1_0, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_1 268 q := by decide +kernel
private theorem elevenTwoOrbitOK117_1_1 : ∀ q∈elevenTwoWires117_1_1, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_1 268 q := by decide +kernel
private theorem elevenTwoOrbitOK117_1_2 : ∀ q∈elevenTwoWires117_1_2, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_1 268 q := by decide +kernel
private theorem elevenTwoOrbitOK117_1Suffix1 : ∀ q∈elevenTwoWires117_1Suffix1, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_1 268 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape117 elevenTwoFix117_1 268 q) elevenTwoWires117_1_1 elevenTwoWires117_1_2 elevenTwoOrbitOK117_1_1 elevenTwoOrbitOK117_1_2
private theorem elevenTwoOrbitOK117_1Suffix0 : ∀ q∈elevenTwoWires117_1Suffix0, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_1 268 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape117 elevenTwoFix117_1 268 q) elevenTwoWires117_1_0 elevenTwoWires117_1Suffix1 elevenTwoOrbitOK117_1_0 elevenTwoOrbitOK117_1Suffix1

theorem elevenTwoOrbitOK117_1 : ∀ q∈elevenTwoWires117_1, orbitChoiceValid elevenTwoShape117 elevenTwoFix117_1 268 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape117 elevenTwoFix117_1 268 q (by decide +kernel) (elevenTwoOrbitOK117_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
