import CardinalityElevenTwoTree126Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK126_3_0 : ∀ q∈elevenTwoWires126_3_0, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_3 13 q := by decide +kernel
private theorem elevenTwoOrbitOK126_3_1 : ∀ q∈elevenTwoWires126_3_1, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_3 13 q := by decide +kernel
private theorem elevenTwoOrbitOK126_3Suffix0 : ∀ q∈elevenTwoWires126_3Suffix0, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_3 13 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape126 elevenTwoFix126_3 13 q) elevenTwoWires126_3_0 elevenTwoWires126_3_1 elevenTwoOrbitOK126_3_0 elevenTwoOrbitOK126_3_1

theorem elevenTwoOrbitOK126_3 : ∀ q∈elevenTwoWires126_3, orbitChoiceValid elevenTwoShape126 elevenTwoFix126_3 13 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape126 elevenTwoFix126_3 13 q (by decide +kernel) (elevenTwoOrbitOK126_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
