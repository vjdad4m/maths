import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape92 : OmissionShape := [(1,0), (1,0), (1,0), (2,4)]
def nineOuterRepairMask92 : ℕ := 13355434476262139345575707703897388881014416640993984597988602540711360152190811908424052146286304720916867638277525046329622190525316950142871714117189761
theorem nineOuterRepairMask92OK : binaryLPSlots 9 nineOuterRepairShape92 nineOuterRepairMask92 := by decide +kernel

end UnionClosedBoundary.FiniteMask
