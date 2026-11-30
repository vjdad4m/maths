import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape69 : OmissionShape := [(1,1), (1,1), (1,2), (2,0)]
def nineOuterRepairMask69 : ℕ := 11577545476018428230396984878490063092475748838773820320683085991721933416080742399496746786887014411578072539420527944158227623512605193882651763998246913
theorem nineOuterRepairMask69OK : binaryLPSlots 9 nineOuterRepairShape69 nineOuterRepairMask69 := by decide +kernel

end UnionClosedBoundary.FiniteMask
