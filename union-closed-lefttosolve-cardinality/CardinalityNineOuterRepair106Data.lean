import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape106 : OmissionShape := [(1,1), (1,1), (1,1), (1,2)]
def nineOuterRepairMask106 : ℕ := 11577545476018428231024595299772474260830480359839712175459988551760065736979548305463649694399966033231849291040722988294541576687474551539789815605151745
theorem nineOuterRepairMask106OK : binaryLPSlots 9 nineOuterRepairShape106 nineOuterRepairMask106 := by decide +kernel

end UnionClosedBoundary.FiniteMask
