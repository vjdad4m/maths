import CardinalityElevenThreeTree65Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK65_2_0 : ∀ q∈elevenThreeWires65_2_0, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_2 777 q := by decide +kernel
private theorem elevenThreeOrbitOK65_2_1 : ∀ q∈elevenThreeWires65_2_1, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_2 777 q := by decide +kernel
private theorem elevenThreeOrbitOK65_2_2 : ∀ q∈elevenThreeWires65_2_2, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_2 777 q := by decide +kernel
private theorem elevenThreeOrbitOK65_2Suffix1 : ∀ q∈elevenThreeWires65_2Suffix1, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_2 777 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape65 elevenThreeFix65_2 777 q) elevenThreeWires65_2_1 elevenThreeWires65_2_2 elevenThreeOrbitOK65_2_1 elevenThreeOrbitOK65_2_2
private theorem elevenThreeOrbitOK65_2Suffix0 : ∀ q∈elevenThreeWires65_2Suffix0, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_2 777 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape65 elevenThreeFix65_2 777 q) elevenThreeWires65_2_0 elevenThreeWires65_2Suffix1 elevenThreeOrbitOK65_2_0 elevenThreeOrbitOK65_2Suffix1

theorem elevenThreeOrbitOK65_2 : ∀ q∈elevenThreeWires65_2, orbitChoiceValid elevenThreeShape65 elevenThreeFix65_2 777 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape65 elevenThreeFix65_2 777 q (by decide +kernel) (elevenThreeOrbitOK65_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
