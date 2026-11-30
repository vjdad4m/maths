import CardinalityElevenTwoTree191Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK191_9_0 : ∀ q∈elevenTwoWires191_9_0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_9 840 q := by decide +kernel
private theorem elevenTwoOrbitOK191_9_1 : ∀ q∈elevenTwoWires191_9_1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_9 840 q := by decide +kernel
private theorem elevenTwoOrbitOK191_9Suffix0 : ∀ q∈elevenTwoWires191_9Suffix0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_9 840 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_9 840 q) elevenTwoWires191_9_0 elevenTwoWires191_9_1 elevenTwoOrbitOK191_9_0 elevenTwoOrbitOK191_9_1

theorem elevenTwoOrbitOK191_9 : ∀ q∈elevenTwoWires191_9, orbitChoiceValid elevenTwoShape191 elevenTwoFix191_9 840 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape191 elevenTwoFix191_9 840 q (by decide +kernel) (elevenTwoOrbitOK191_9Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
