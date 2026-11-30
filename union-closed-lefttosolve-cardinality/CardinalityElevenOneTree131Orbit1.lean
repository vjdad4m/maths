import CardinalityElevenOneTree131Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK131_1_0 : ∀ q∈elevenOneWires131_1_0, orbitChoiceFast elevenOneShape131 elevenOneFix131_1 224 q := by decide +kernel
private theorem elevenOneOrbitOK131_1_1 : ∀ q∈elevenOneWires131_1_1, orbitChoiceFast elevenOneShape131 elevenOneFix131_1 224 q := by decide +kernel
private theorem elevenOneOrbitOK131_1_2 : ∀ q∈elevenOneWires131_1_2, orbitChoiceFast elevenOneShape131 elevenOneFix131_1 224 q := by decide +kernel
private theorem elevenOneOrbitOK131_1Suffix1 : ∀ q∈elevenOneWires131_1Suffix1, orbitChoiceFast elevenOneShape131 elevenOneFix131_1 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape131 elevenOneFix131_1 224 q) elevenOneWires131_1_1 elevenOneWires131_1_2 elevenOneOrbitOK131_1_1 elevenOneOrbitOK131_1_2
private theorem elevenOneOrbitOK131_1Suffix0 : ∀ q∈elevenOneWires131_1Suffix0, orbitChoiceFast elevenOneShape131 elevenOneFix131_1 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape131 elevenOneFix131_1 224 q) elevenOneWires131_1_0 elevenOneWires131_1Suffix1 elevenOneOrbitOK131_1_0 elevenOneOrbitOK131_1Suffix1

theorem elevenOneOrbitOK131_1 : ∀ q∈elevenOneWires131_1, orbitChoiceValid elevenOneShape131 elevenOneFix131_1 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape131 elevenOneFix131_1 224 q (by decide +kernel) (elevenOneOrbitOK131_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
