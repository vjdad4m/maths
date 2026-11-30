import CardinalityElevenTwoTree117Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK117_3_0 : ∀ q∈elevenTwoWires117_3_0, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_3 780 q := by decide +kernel
private theorem elevenTwoOrbitOK117_3_1 : ∀ q∈elevenTwoWires117_3_1, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_3 780 q := by decide +kernel
private theorem elevenTwoOrbitOK117_3_2 : ∀ q∈elevenTwoWires117_3_2, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_3 780 q := by decide +kernel
private theorem elevenTwoOrbitOK117_3Suffix1 : ∀ q∈elevenTwoWires117_3Suffix1, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_3 780 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape117 elevenTwoFix117_3 780 q) elevenTwoWires117_3_1 elevenTwoWires117_3_2 elevenTwoOrbitOK117_3_1 elevenTwoOrbitOK117_3_2
private theorem elevenTwoOrbitOK117_3Suffix0 : ∀ q∈elevenTwoWires117_3Suffix0, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_3 780 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape117 elevenTwoFix117_3 780 q) elevenTwoWires117_3_0 elevenTwoWires117_3Suffix1 elevenTwoOrbitOK117_3_0 elevenTwoOrbitOK117_3Suffix1

theorem elevenTwoOrbitOK117_3 : ∀ q∈elevenTwoWires117_3, orbitChoiceValid elevenTwoShape117 elevenTwoFix117_3 780 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape117 elevenTwoFix117_3 780 q (by decide +kernel) (elevenTwoOrbitOK117_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
