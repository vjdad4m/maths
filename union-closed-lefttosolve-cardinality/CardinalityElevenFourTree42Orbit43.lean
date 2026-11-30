import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_43_0 : ∀ q∈elevenFourWires42_43_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_43 1618 q := by decide +kernel
private theorem elevenFourOrbitOK42_43_1 : ∀ q∈elevenFourWires42_43_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_43 1618 q := by decide +kernel
private theorem elevenFourOrbitOK42_43Suffix0 : ∀ q∈elevenFourWires42_43Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_43 1618 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_43 1618 q) elevenFourWires42_43_0 elevenFourWires42_43_1 elevenFourOrbitOK42_43_0 elevenFourOrbitOK42_43_1

theorem elevenFourOrbitOK42_43 : ∀ q∈elevenFourWires42_43, orbitChoiceValid elevenFourShape42 elevenFourFix42_43 1618 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_43 1618 q (by decide +kernel) (elevenFourOrbitOK42_43Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
