import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_19_0 : ∀ q∈elevenThreeWires112_19_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_19 588 q := by decide +kernel
private theorem elevenThreeOrbitOK112_19_1 : ∀ q∈elevenThreeWires112_19_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_19 588 q := by decide +kernel
private theorem elevenThreeOrbitOK112_19Suffix0 : ∀ q∈elevenThreeWires112_19Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_19 588 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_19 588 q) elevenThreeWires112_19_0 elevenThreeWires112_19_1 elevenThreeOrbitOK112_19_0 elevenThreeOrbitOK112_19_1

theorem elevenThreeOrbitOK112_19 : ∀ q∈elevenThreeWires112_19, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_19 588 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_19 588 q (by decide +kernel) (elevenThreeOrbitOK112_19Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
