import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_20_0 : ∀ q∈elevenThreeWires75_20_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_20 42 q := by decide +kernel

theorem elevenThreeOrbitOK75_20 : ∀ q∈elevenThreeWires75_20, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_20 42 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_20 42 q (by decide +kernel) (elevenThreeOrbitOK75_20_0 q hq)

end UnionClosedBoundary.FiniteMask
