import CardinalityElevenTwoTree189Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK189_2_0 : ∀ q∈elevenTwoWires189_2_0, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_2 102 q := by decide +kernel
private theorem elevenTwoOrbitOK189_2_1 : ∀ q∈elevenTwoWires189_2_1, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_2 102 q := by decide +kernel
private theorem elevenTwoOrbitOK189_2_2 : ∀ q∈elevenTwoWires189_2_2, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_2 102 q := by decide +kernel
private theorem elevenTwoOrbitOK189_2Suffix1 : ∀ q∈elevenTwoWires189_2Suffix1, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_2 102 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape189 elevenTwoFix189_2 102 q) elevenTwoWires189_2_1 elevenTwoWires189_2_2 elevenTwoOrbitOK189_2_1 elevenTwoOrbitOK189_2_2
private theorem elevenTwoOrbitOK189_2Suffix0 : ∀ q∈elevenTwoWires189_2Suffix0, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_2 102 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape189 elevenTwoFix189_2 102 q) elevenTwoWires189_2_0 elevenTwoWires189_2Suffix1 elevenTwoOrbitOK189_2_0 elevenTwoOrbitOK189_2Suffix1

theorem elevenTwoOrbitOK189_2 : ∀ q∈elevenTwoWires189_2, orbitChoiceValid elevenTwoShape189 elevenTwoFix189_2 102 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape189 elevenTwoFix189_2 102 q (by decide +kernel) (elevenTwoOrbitOK189_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
