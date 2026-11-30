import CardinalityElevenTwoTree189Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK189_3_0 : ∀ q∈elevenTwoWires189_3_0, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_3 38 q := by decide +kernel
private theorem elevenTwoOrbitOK189_3_1 : ∀ q∈elevenTwoWires189_3_1, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_3 38 q := by decide +kernel
private theorem elevenTwoOrbitOK189_3Suffix0 : ∀ q∈elevenTwoWires189_3Suffix0, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_3 38 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape189 elevenTwoFix189_3 38 q) elevenTwoWires189_3_0 elevenTwoWires189_3_1 elevenTwoOrbitOK189_3_0 elevenTwoOrbitOK189_3_1

theorem elevenTwoOrbitOK189_3 : ∀ q∈elevenTwoWires189_3, orbitChoiceValid elevenTwoShape189 elevenTwoFix189_3 38 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape189 elevenTwoFix189_3 38 q (by decide +kernel) (elevenTwoOrbitOK189_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
