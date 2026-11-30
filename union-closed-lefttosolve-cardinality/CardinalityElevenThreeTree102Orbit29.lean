import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_29_0 : ∀ q∈elevenThreeWires102_29_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_29 1360 q := by decide +kernel

theorem elevenThreeOrbitOK102_29 : ∀ q∈elevenThreeWires102_29, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_29 1360 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_29 1360 q (by decide +kernel) (elevenThreeOrbitOK102_29_0 q hq)

end UnionClosedBoundary.FiniteMask
