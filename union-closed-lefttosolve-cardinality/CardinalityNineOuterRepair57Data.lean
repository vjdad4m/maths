import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape57 : OmissionShape := [(1,0), (1,1), (1,1), (2,0), (2,0)]
def nineOuterRepairMask57 : ℕ := 12776658061942519972048219085675665602353697850859129393171591784384388418716877938443915073843505065287963929389226411348199151095052988061189996906807425
theorem nineOuterRepairMask57OK : binaryLPSlots 9 nineOuterRepairShape57 nineOuterRepairMask57 := by decide +kernel

end UnionClosedBoundary.FiniteMask
