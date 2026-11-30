import CardinalityElevenOneTree45Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK45_1_0 : ∀ q∈elevenOneWires45_1_0, orbitChoiceFast elevenOneShape45 elevenOneFix45_1 392 q := by decide +kernel
private theorem elevenOneOrbitOK45_1_1 : ∀ q∈elevenOneWires45_1_1, orbitChoiceFast elevenOneShape45 elevenOneFix45_1 392 q := by decide +kernel
private theorem elevenOneOrbitOK45_1Suffix0 : ∀ q∈elevenOneWires45_1Suffix0, orbitChoiceFast elevenOneShape45 elevenOneFix45_1 392 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape45 elevenOneFix45_1 392 q) elevenOneWires45_1_0 elevenOneWires45_1_1 elevenOneOrbitOK45_1_0 elevenOneOrbitOK45_1_1

theorem elevenOneOrbitOK45_1 : ∀ q∈elevenOneWires45_1, orbitChoiceValid elevenOneShape45 elevenOneFix45_1 392 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape45 elevenOneFix45_1 392 q (by decide +kernel) (elevenOneOrbitOK45_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
