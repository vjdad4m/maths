import CardinalityElevenOneTree205Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK205_3_0 : ∀ q∈elevenOneWires205_3_0, orbitChoiceFast elevenOneShape205 elevenOneFix205_3 774 q := by decide +kernel
private theorem elevenOneOrbitOK205_3_1 : ∀ q∈elevenOneWires205_3_1, orbitChoiceFast elevenOneShape205 elevenOneFix205_3 774 q := by decide +kernel
private theorem elevenOneOrbitOK205_3_2 : ∀ q∈elevenOneWires205_3_2, orbitChoiceFast elevenOneShape205 elevenOneFix205_3 774 q := by decide +kernel
private theorem elevenOneOrbitOK205_3_3 : ∀ q∈elevenOneWires205_3_3, orbitChoiceFast elevenOneShape205 elevenOneFix205_3 774 q := by decide +kernel
private theorem elevenOneOrbitOK205_3Suffix2 : ∀ q∈elevenOneWires205_3Suffix2, orbitChoiceFast elevenOneShape205 elevenOneFix205_3 774 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape205 elevenOneFix205_3 774 q) elevenOneWires205_3_2 elevenOneWires205_3_3 elevenOneOrbitOK205_3_2 elevenOneOrbitOK205_3_3
private theorem elevenOneOrbitOK205_3Suffix1 : ∀ q∈elevenOneWires205_3Suffix1, orbitChoiceFast elevenOneShape205 elevenOneFix205_3 774 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape205 elevenOneFix205_3 774 q) elevenOneWires205_3_1 elevenOneWires205_3Suffix2 elevenOneOrbitOK205_3_1 elevenOneOrbitOK205_3Suffix2
private theorem elevenOneOrbitOK205_3Suffix0 : ∀ q∈elevenOneWires205_3Suffix0, orbitChoiceFast elevenOneShape205 elevenOneFix205_3 774 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape205 elevenOneFix205_3 774 q) elevenOneWires205_3_0 elevenOneWires205_3Suffix1 elevenOneOrbitOK205_3_0 elevenOneOrbitOK205_3Suffix1

theorem elevenOneOrbitOK205_3 : ∀ q∈elevenOneWires205_3, orbitChoiceValid elevenOneShape205 elevenOneFix205_3 774 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape205 elevenOneFix205_3 774 q (by decide +kernel) (elevenOneOrbitOK205_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
