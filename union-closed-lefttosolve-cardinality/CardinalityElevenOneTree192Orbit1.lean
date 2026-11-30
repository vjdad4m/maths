import CardinalityElevenOneTree192Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK192_1_0 : ∀ q∈elevenOneWires192_1_0, orbitChoiceFast elevenOneShape192 elevenOneFix192_1 518 q := by decide +kernel
private theorem elevenOneOrbitOK192_1_1 : ∀ q∈elevenOneWires192_1_1, orbitChoiceFast elevenOneShape192 elevenOneFix192_1 518 q := by decide +kernel
private theorem elevenOneOrbitOK192_1Suffix0 : ∀ q∈elevenOneWires192_1Suffix0, orbitChoiceFast elevenOneShape192 elevenOneFix192_1 518 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape192 elevenOneFix192_1 518 q) elevenOneWires192_1_0 elevenOneWires192_1_1 elevenOneOrbitOK192_1_0 elevenOneOrbitOK192_1_1

theorem elevenOneOrbitOK192_1 : ∀ q∈elevenOneWires192_1, orbitChoiceValid elevenOneShape192 elevenOneFix192_1 518 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape192 elevenOneFix192_1 518 q (by decide +kernel) (elevenOneOrbitOK192_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
