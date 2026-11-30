import CardinalityElevenOneTree191Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK191_1_0 : ∀ q∈elevenOneWires191_1_0, orbitChoiceFast elevenOneShape191 elevenOneFix191_1 1542 q := by decide +kernel

theorem elevenOneOrbitOK191_1 : ∀ q∈elevenOneWires191_1, orbitChoiceValid elevenOneShape191 elevenOneFix191_1 1542 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape191 elevenOneFix191_1 1542 q (by decide +kernel) (elevenOneOrbitOK191_1_0 q hq)

end UnionClosedBoundary.FiniteMask
