import CardinalityElevenTwoTree117Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK117_2_0 : ∀ q∈elevenTwoWires117_2_0, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_2 772 q := by decide +kernel
private theorem elevenTwoOrbitOK117_2_1 : ∀ q∈elevenTwoWires117_2_1, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_2 772 q := by decide +kernel
private theorem elevenTwoOrbitOK117_2Suffix0 : ∀ q∈elevenTwoWires117_2Suffix0, orbitChoiceFast elevenTwoShape117 elevenTwoFix117_2 772 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape117 elevenTwoFix117_2 772 q) elevenTwoWires117_2_0 elevenTwoWires117_2_1 elevenTwoOrbitOK117_2_0 elevenTwoOrbitOK117_2_1

theorem elevenTwoOrbitOK117_2 : ∀ q∈elevenTwoWires117_2, orbitChoiceValid elevenTwoShape117 elevenTwoFix117_2 772 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape117 elevenTwoFix117_2 772 q (by decide +kernel) (elevenTwoOrbitOK117_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
