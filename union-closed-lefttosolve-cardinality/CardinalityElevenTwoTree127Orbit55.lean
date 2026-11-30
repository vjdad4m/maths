import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_55_0 : ∀ q∈elevenTwoWires127_55_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_55 1636 q := by decide +kernel
private theorem elevenTwoOrbitOK127_55_1 : ∀ q∈elevenTwoWires127_55_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_55 1636 q := by decide +kernel
private theorem elevenTwoOrbitOK127_55_2 : ∀ q∈elevenTwoWires127_55_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_55 1636 q := by decide +kernel
private theorem elevenTwoOrbitOK127_55Suffix1 : ∀ q∈elevenTwoWires127_55Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_55 1636 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_55 1636 q) elevenTwoWires127_55_1 elevenTwoWires127_55_2 elevenTwoOrbitOK127_55_1 elevenTwoOrbitOK127_55_2
private theorem elevenTwoOrbitOK127_55Suffix0 : ∀ q∈elevenTwoWires127_55Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_55 1636 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_55 1636 q) elevenTwoWires127_55_0 elevenTwoWires127_55Suffix1 elevenTwoOrbitOK127_55_0 elevenTwoOrbitOK127_55Suffix1

theorem elevenTwoOrbitOK127_55 : ∀ q∈elevenTwoWires127_55, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_55 1636 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_55 1636 q (by decide +kernel) (elevenTwoOrbitOK127_55Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
