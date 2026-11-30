import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_52_0 : ∀ q∈elevenTwoWires127_52_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_52 37 q := by decide +kernel
private theorem elevenTwoOrbitOK127_52_1 : ∀ q∈elevenTwoWires127_52_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_52 37 q := by decide +kernel
private theorem elevenTwoOrbitOK127_52Suffix0 : ∀ q∈elevenTwoWires127_52Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_52 37 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_52 37 q) elevenTwoWires127_52_0 elevenTwoWires127_52_1 elevenTwoOrbitOK127_52_0 elevenTwoOrbitOK127_52_1

theorem elevenTwoOrbitOK127_52 : ∀ q∈elevenTwoWires127_52, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_52 37 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_52 37 q (by decide +kernel) (elevenTwoOrbitOK127_52Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
