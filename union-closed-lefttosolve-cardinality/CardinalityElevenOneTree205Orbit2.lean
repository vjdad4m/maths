import CardinalityElevenOneTree205Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK205_2_0 : ∀ q∈elevenOneWires205_2_0, orbitChoiceFast elevenOneShape205 elevenOneFix205_2 270 q := by decide +kernel
private theorem elevenOneOrbitOK205_2_1 : ∀ q∈elevenOneWires205_2_1, orbitChoiceFast elevenOneShape205 elevenOneFix205_2 270 q := by decide +kernel
private theorem elevenOneOrbitOK205_2_2 : ∀ q∈elevenOneWires205_2_2, orbitChoiceFast elevenOneShape205 elevenOneFix205_2 270 q := by decide +kernel
private theorem elevenOneOrbitOK205_2_3 : ∀ q∈elevenOneWires205_2_3, orbitChoiceFast elevenOneShape205 elevenOneFix205_2 270 q := by decide +kernel
private theorem elevenOneOrbitOK205_2Suffix2 : ∀ q∈elevenOneWires205_2Suffix2, orbitChoiceFast elevenOneShape205 elevenOneFix205_2 270 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape205 elevenOneFix205_2 270 q) elevenOneWires205_2_2 elevenOneWires205_2_3 elevenOneOrbitOK205_2_2 elevenOneOrbitOK205_2_3
private theorem elevenOneOrbitOK205_2Suffix1 : ∀ q∈elevenOneWires205_2Suffix1, orbitChoiceFast elevenOneShape205 elevenOneFix205_2 270 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape205 elevenOneFix205_2 270 q) elevenOneWires205_2_1 elevenOneWires205_2Suffix2 elevenOneOrbitOK205_2_1 elevenOneOrbitOK205_2Suffix2
private theorem elevenOneOrbitOK205_2Suffix0 : ∀ q∈elevenOneWires205_2Suffix0, orbitChoiceFast elevenOneShape205 elevenOneFix205_2 270 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape205 elevenOneFix205_2 270 q) elevenOneWires205_2_0 elevenOneWires205_2Suffix1 elevenOneOrbitOK205_2_0 elevenOneOrbitOK205_2Suffix1

theorem elevenOneOrbitOK205_2 : ∀ q∈elevenOneWires205_2, orbitChoiceValid elevenOneShape205 elevenOneFix205_2 270 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape205 elevenOneFix205_2 270 q (by decide +kernel) (elevenOneOrbitOK205_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
