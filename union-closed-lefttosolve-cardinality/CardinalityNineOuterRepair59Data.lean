import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape59 : OmissionShape := [(1,0), (1,0), (1,0), (2,1), (3,0)]
def nineOuterRepairMask59 : ℕ := 13355434476262139345575707660743655228378878525189386980838019226183355965580866374026993576284215690544788249006021743670738254644321593302104037069422721
theorem nineOuterRepairMask59OK : binaryLPSlots 9 nineOuterRepairShape59 nineOuterRepairMask59 := by decide +kernel

end UnionClosedBoundary.FiniteMask
