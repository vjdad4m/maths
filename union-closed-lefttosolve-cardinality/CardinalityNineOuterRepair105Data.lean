import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape105 : OmissionShape := [(1,0), (1,1), (1,2), (1,2)]
def nineOuterRepairMask105 : ℕ := 12776658061954095236303064275783135984982184606990048443184374071172298511491559439682392210393309891740507644907560109387047559741610734099742782400757889
theorem nineOuterRepairMask105OK : binaryLPSlots 9 nineOuterRepairShape105 nineOuterRepairMask105 := by decide +kernel

end UnionClosedBoundary.FiniteMask
