import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_48_0 : ∀ q∈elevenThreeWires75_48_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_48 152 q := by decide +kernel

theorem elevenThreeOrbitOK75_48 : ∀ q∈elevenThreeWires75_48, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_48 152 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_48 152 q (by decide +kernel) (elevenThreeOrbitOK75_48_0 q hq)

end UnionClosedBoundary.FiniteMask
