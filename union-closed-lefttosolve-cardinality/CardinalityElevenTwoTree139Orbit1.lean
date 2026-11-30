import CardinalityElevenTwoTree139Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK139_1_0 : ∀ q∈elevenTwoWires139_1_0, orbitChoiceFast elevenTwoShape139 elevenTwoFix139_1 448 q := by decide +kernel
private theorem elevenTwoOrbitOK139_1_1 : ∀ q∈elevenTwoWires139_1_1, orbitChoiceFast elevenTwoShape139 elevenTwoFix139_1 448 q := by decide +kernel
private theorem elevenTwoOrbitOK139_1Suffix0 : ∀ q∈elevenTwoWires139_1Suffix0, orbitChoiceFast elevenTwoShape139 elevenTwoFix139_1 448 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape139 elevenTwoFix139_1 448 q) elevenTwoWires139_1_0 elevenTwoWires139_1_1 elevenTwoOrbitOK139_1_0 elevenTwoOrbitOK139_1_1

theorem elevenTwoOrbitOK139_1 : ∀ q∈elevenTwoWires139_1, orbitChoiceValid elevenTwoShape139 elevenTwoFix139_1 448 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape139 elevenTwoFix139_1 448 q (by decide +kernel) (elevenTwoOrbitOK139_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
