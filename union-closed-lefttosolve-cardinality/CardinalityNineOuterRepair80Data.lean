import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape80 : OmissionShape := [(1,0), (1,1), (1,1), (3,1)]
def nineOuterRepairMask80 : ℕ := 12776658061942519972048219085514401505682006822999063615589303985586343326415538659679394083296769886661902142862322325108507404242374766532426590536597633
theorem nineOuterRepairMask80OK : binaryLPSlots 9 nineOuterRepairShape80 nineOuterRepairMask80 := by decide +kernel

end UnionClosedBoundary.FiniteMask
