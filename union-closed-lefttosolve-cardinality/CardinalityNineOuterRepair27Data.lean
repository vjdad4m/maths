import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape27 : OmissionShape := [(1,1), (1,2), (3,1)]
def nineOuterRepairMask27 : ℕ := 11577379249151579873366069530527407765517849802537081729422988472268338742407913265036679807692885745797471532450005586439223948321669389323127874354939905
theorem nineOuterRepairMask27OK : binaryLPSlots 9 nineOuterRepairShape27 nineOuterRepairMask27 := by decide +kernel

end UnionClosedBoundary.FiniteMask
