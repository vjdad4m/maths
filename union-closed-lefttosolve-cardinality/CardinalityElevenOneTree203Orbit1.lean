import CardinalityElevenOneTree203Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK203_1_0 : ∀ q∈elevenOneWires203_1_0, orbitChoiceFast elevenOneShape203 elevenOneFix203_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK203_1_1 : ∀ q∈elevenOneWires203_1_1, orbitChoiceFast elevenOneShape203 elevenOneFix203_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK203_1Suffix0 : ∀ q∈elevenOneWires203_1Suffix0, orbitChoiceFast elevenOneShape203 elevenOneFix203_1 14 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape203 elevenOneFix203_1 14 q) elevenOneWires203_1_0 elevenOneWires203_1_1 elevenOneOrbitOK203_1_0 elevenOneOrbitOK203_1_1

theorem elevenOneOrbitOK203_1 : ∀ q∈elevenOneWires203_1, orbitChoiceValid elevenOneShape203 elevenOneFix203_1 14 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape203 elevenOneFix203_1 14 q (by decide +kernel) (elevenOneOrbitOK203_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
