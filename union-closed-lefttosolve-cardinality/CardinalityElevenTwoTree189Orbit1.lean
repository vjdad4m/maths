import CardinalityElevenTwoTree189Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK189_1_0 : ∀ q∈elevenTwoWires189_1_0, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_1 98 q := by decide +kernel
private theorem elevenTwoOrbitOK189_1_1 : ∀ q∈elevenTwoWires189_1_1, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_1 98 q := by decide +kernel
private theorem elevenTwoOrbitOK189_1_2 : ∀ q∈elevenTwoWires189_1_2, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_1 98 q := by decide +kernel
private theorem elevenTwoOrbitOK189_1Suffix1 : ∀ q∈elevenTwoWires189_1Suffix1, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_1 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape189 elevenTwoFix189_1 98 q) elevenTwoWires189_1_1 elevenTwoWires189_1_2 elevenTwoOrbitOK189_1_1 elevenTwoOrbitOK189_1_2
private theorem elevenTwoOrbitOK189_1Suffix0 : ∀ q∈elevenTwoWires189_1Suffix0, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_1 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape189 elevenTwoFix189_1 98 q) elevenTwoWires189_1_0 elevenTwoWires189_1Suffix1 elevenTwoOrbitOK189_1_0 elevenTwoOrbitOK189_1Suffix1

theorem elevenTwoOrbitOK189_1 : ∀ q∈elevenTwoWires189_1, orbitChoiceValid elevenTwoShape189 elevenTwoFix189_1 98 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape189 elevenTwoFix189_1 98 q (by decide +kernel) (elevenTwoOrbitOK189_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
