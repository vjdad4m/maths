import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_18_0 : ∀ q∈elevenThreeWires112_18_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_18 577 q := by decide +kernel

theorem elevenThreeOrbitOK112_18 : ∀ q∈elevenThreeWires112_18, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_18 577 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_18 577 q (by decide +kernel) (elevenThreeOrbitOK112_18_0 q hq)

end UnionClosedBoundary.FiniteMask
