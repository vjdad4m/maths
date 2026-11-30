import CardinalityElevenFourTree78Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK78_1_0 : ∀ q∈elevenFourWires78_1_0, orbitChoiceFast elevenFourShape78 elevenFourFix78_1 416 q := by decide +kernel

theorem elevenFourOrbitOK78_1 : ∀ q∈elevenFourWires78_1, orbitChoiceValid elevenFourShape78 elevenFourFix78_1 416 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape78 elevenFourFix78_1 416 q (by decide +kernel) (elevenFourOrbitOK78_1_0 q hq)

end UnionClosedBoundary.FiniteMask
