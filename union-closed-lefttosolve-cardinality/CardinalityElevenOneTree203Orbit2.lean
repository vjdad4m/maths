import CardinalityElevenOneTree203Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK203_2_0 : ∀ q∈elevenOneWires203_2_0, orbitChoiceFast elevenOneShape203 elevenOneFix203_2 198 q := by decide +kernel
private theorem elevenOneOrbitOK203_2_1 : ∀ q∈elevenOneWires203_2_1, orbitChoiceFast elevenOneShape203 elevenOneFix203_2 198 q := by decide +kernel
private theorem elevenOneOrbitOK203_2Suffix0 : ∀ q∈elevenOneWires203_2Suffix0, orbitChoiceFast elevenOneShape203 elevenOneFix203_2 198 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape203 elevenOneFix203_2 198 q) elevenOneWires203_2_0 elevenOneWires203_2_1 elevenOneOrbitOK203_2_0 elevenOneOrbitOK203_2_1

theorem elevenOneOrbitOK203_2 : ∀ q∈elevenOneWires203_2, orbitChoiceValid elevenOneShape203 elevenOneFix203_2 198 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape203 elevenOneFix203_2 198 q (by decide +kernel) (elevenOneOrbitOK203_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
