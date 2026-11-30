import CardinalityElevenThreeTree65Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK65_3_0 : ∀ q∈elevenThreeWires65_3_0, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_3 281 q := by decide +kernel
private theorem elevenThreeOrbitOK65_3_1 : ∀ q∈elevenThreeWires65_3_1, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_3 281 q := by decide +kernel
private theorem elevenThreeOrbitOK65_3_2 : ∀ q∈elevenThreeWires65_3_2, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_3 281 q := by decide +kernel
private theorem elevenThreeOrbitOK65_3Suffix1 : ∀ q∈elevenThreeWires65_3Suffix1, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_3 281 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape65 elevenThreeFix65_3 281 q) elevenThreeWires65_3_1 elevenThreeWires65_3_2 elevenThreeOrbitOK65_3_1 elevenThreeOrbitOK65_3_2
private theorem elevenThreeOrbitOK65_3Suffix0 : ∀ q∈elevenThreeWires65_3Suffix0, orbitChoiceFast elevenThreeShape65 elevenThreeFix65_3 281 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape65 elevenThreeFix65_3 281 q) elevenThreeWires65_3_0 elevenThreeWires65_3Suffix1 elevenThreeOrbitOK65_3_0 elevenThreeOrbitOK65_3Suffix1

theorem elevenThreeOrbitOK65_3 : ∀ q∈elevenThreeWires65_3, orbitChoiceValid elevenThreeShape65 elevenThreeFix65_3 281 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape65 elevenThreeFix65_3 281 q (by decide +kernel) (elevenThreeOrbitOK65_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
