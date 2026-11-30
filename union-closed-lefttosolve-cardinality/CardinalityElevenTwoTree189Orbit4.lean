import CardinalityElevenTwoTree189Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK189_4_0 : ∀ q∈elevenTwoWires189_4_0, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_4 1570 q := by decide +kernel
private theorem elevenTwoOrbitOK189_4_1 : ∀ q∈elevenTwoWires189_4_1, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_4 1570 q := by decide +kernel
private theorem elevenTwoOrbitOK189_4Suffix0 : ∀ q∈elevenTwoWires189_4Suffix0, orbitChoiceFast elevenTwoShape189 elevenTwoFix189_4 1570 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape189 elevenTwoFix189_4 1570 q) elevenTwoWires189_4_0 elevenTwoWires189_4_1 elevenTwoOrbitOK189_4_0 elevenTwoOrbitOK189_4_1

theorem elevenTwoOrbitOK189_4 : ∀ q∈elevenTwoWires189_4, orbitChoiceValid elevenTwoShape189 elevenTwoFix189_4 1570 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape189 elevenTwoFix189_4 1570 q (by decide +kernel) (elevenTwoOrbitOK189_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
