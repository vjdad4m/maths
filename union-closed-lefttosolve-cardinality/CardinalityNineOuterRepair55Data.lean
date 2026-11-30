import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape55 : OmissionShape := [(1,0), (1,7)]
def nineOuterRepairMask55 : ℕ := 12737417533445467244595323748295553821065995523366379229622968344399113973825591895545974065207224066030330682648573698002142706913433986749487501681893377
theorem nineOuterRepairMask55OK : binaryLPSlots 9 nineOuterRepairShape55 nineOuterRepairMask55 := by decide +kernel

end UnionClosedBoundary.FiniteMask
