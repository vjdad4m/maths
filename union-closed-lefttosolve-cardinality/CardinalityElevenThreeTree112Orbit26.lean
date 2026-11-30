import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_26_0 : ∀ q∈elevenThreeWires112_26_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_26 840 q := by decide +kernel
private theorem elevenThreeOrbitOK112_26_1 : ∀ q∈elevenThreeWires112_26_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_26 840 q := by decide +kernel
private theorem elevenThreeOrbitOK112_26Suffix0 : ∀ q∈elevenThreeWires112_26Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_26 840 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_26 840 q) elevenThreeWires112_26_0 elevenThreeWires112_26_1 elevenThreeOrbitOK112_26_0 elevenThreeOrbitOK112_26_1

theorem elevenThreeOrbitOK112_26 : ∀ q∈elevenThreeWires112_26, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_26 840 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_26 840 q (by decide +kernel) (elevenThreeOrbitOK112_26Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
