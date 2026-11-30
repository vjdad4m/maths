import CardinalityElevenThreeTree65Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK65_1_0 : ∀ q∈elevenThreeWires65_1_0, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_1 265 q := by decide +kernel
private theorem elevenThreeOrbitOK65_1_1 : ∀ q∈elevenThreeWires65_1_1, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_1 265 q := by decide +kernel
private theorem elevenThreeOrbitOK65_1_2 : ∀ q∈elevenThreeWires65_1_2, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_1 265 q := by decide +kernel
private theorem elevenThreeOrbitOK65_1Suffix1 : ∀ q∈elevenThreeWires65_1Suffix1, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_1 265 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape65 elevenThreeFix65_1 265 q) elevenThreeWires65_1_1 elevenThreeWires65_1_2 elevenThreeOrbitOK65_1_1 elevenThreeOrbitOK65_1_2
private theorem elevenThreeOrbitOK65_1Suffix0 : ∀ q∈elevenThreeWires65_1Suffix0, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_1 265 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape65 elevenThreeFix65_1 265 q) elevenThreeWires65_1_0 elevenThreeWires65_1Suffix1 elevenThreeOrbitOK65_1_0 elevenThreeOrbitOK65_1Suffix1

theorem elevenThreeOrbitOK65_1 : ∀ q∈elevenThreeWires65_1, orbitChoiceValid elevenThreeShape65 elevenThreeFix65_1 265 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape65 elevenThreeFix65_1 265 q (by decide +kernel) (elevenThreeOrbitOK65_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
