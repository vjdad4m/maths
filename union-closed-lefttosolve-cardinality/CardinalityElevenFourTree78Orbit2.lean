import CardinalityElevenFourTree78Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK78_2_0 : ∀ q∈elevenFourWires78_2_0, orbitChoiceFast elevenFourShape78 elevenFourFix78_2 392 q := by decide +kernel

theorem elevenFourOrbitOK78_2 : ∀ q∈elevenFourWires78_2, orbitChoiceValid elevenFourShape78 elevenFourFix78_2 392 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape78 elevenFourFix78_2 392 q (by decide +kernel) (elevenFourOrbitOK78_2_0 q hq)

end UnionClosedBoundary.FiniteMask
