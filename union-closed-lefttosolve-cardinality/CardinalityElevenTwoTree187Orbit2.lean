import CardinalityElevenTwoTree187Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK187_2_0 : ∀ q∈elevenTwoWires187_2_0, orbitChoiceFast elevenTwoShape187 elevenTwoFix187_2 98 q := by decide +kernel
private theorem elevenTwoOrbitOK187_2_1 : ∀ q∈elevenTwoWires187_2_1, orbitChoiceFast elevenTwoShape187 elevenTwoFix187_2 98 q := by decide +kernel
private theorem elevenTwoOrbitOK187_2Suffix0 : ∀ q∈elevenTwoWires187_2Suffix0, orbitChoiceFast elevenTwoShape187 elevenTwoFix187_2 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape187 elevenTwoFix187_2 98 q) elevenTwoWires187_2_0 elevenTwoWires187_2_1 elevenTwoOrbitOK187_2_0 elevenTwoOrbitOK187_2_1

theorem elevenTwoOrbitOK187_2 : ∀ q∈elevenTwoWires187_2, orbitChoiceValid elevenTwoShape187 elevenTwoFix187_2 98 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape187 elevenTwoFix187_2 98 q (by decide +kernel) (elevenTwoOrbitOK187_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
