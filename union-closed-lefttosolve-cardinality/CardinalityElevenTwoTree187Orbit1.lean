import CardinalityElevenTwoTree187Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK187_1_0 : ∀ q∈elevenTwoWires187_1_0, orbitChoiceFast elevenTwoShape187 elevenTwoFix187_1 1058 q := by decide +kernel
private theorem elevenTwoOrbitOK187_1_1 : ∀ q∈elevenTwoWires187_1_1, orbitChoiceFast elevenTwoShape187 elevenTwoFix187_1 1058 q := by decide +kernel
private theorem elevenTwoOrbitOK187_1Suffix0 : ∀ q∈elevenTwoWires187_1Suffix0, orbitChoiceFast elevenTwoShape187 elevenTwoFix187_1 1058 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape187 elevenTwoFix187_1 1058 q) elevenTwoWires187_1_0 elevenTwoWires187_1_1 elevenTwoOrbitOK187_1_0 elevenTwoOrbitOK187_1_1

theorem elevenTwoOrbitOK187_1 : ∀ q∈elevenTwoWires187_1, orbitChoiceValid elevenTwoShape187 elevenTwoFix187_1 1058 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape187 elevenTwoFix187_1 1058 q (by decide +kernel) (elevenTwoOrbitOK187_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
