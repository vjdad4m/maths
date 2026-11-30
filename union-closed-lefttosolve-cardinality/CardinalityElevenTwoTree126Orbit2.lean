import CardinalityElevenTwoTree126Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK126_2_0 : ∀ q∈elevenTwoWires126_2_0, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_2 29 q := by decide +kernel
private theorem elevenTwoOrbitOK126_2_1 : ∀ q∈elevenTwoWires126_2_1, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_2 29 q := by decide +kernel
private theorem elevenTwoOrbitOK126_2_2 : ∀ q∈elevenTwoWires126_2_2, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_2 29 q := by decide +kernel
private theorem elevenTwoOrbitOK126_2Suffix1 : ∀ q∈elevenTwoWires126_2Suffix1, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_2 29 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape126 elevenTwoFix126_2 29 q) elevenTwoWires126_2_1 elevenTwoWires126_2_2 elevenTwoOrbitOK126_2_1 elevenTwoOrbitOK126_2_2
private theorem elevenTwoOrbitOK126_2Suffix0 : ∀ q∈elevenTwoWires126_2Suffix0, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_2 29 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape126 elevenTwoFix126_2 29 q) elevenTwoWires126_2_0 elevenTwoWires126_2Suffix1 elevenTwoOrbitOK126_2_0 elevenTwoOrbitOK126_2Suffix1

theorem elevenTwoOrbitOK126_2 : ∀ q∈elevenTwoWires126_2, orbitChoiceValid elevenTwoShape126 elevenTwoFix126_2 29 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape126 elevenTwoFix126_2 29 q (by decide +kernel) (elevenTwoOrbitOK126_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
