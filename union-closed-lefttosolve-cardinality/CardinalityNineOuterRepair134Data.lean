import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape134 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,1)]
def nineOuterRepairMask134 : ℕ := 13407807929942597098847186273910239236930042012704388843372056070069869549017069867442046461922213438714293660821054868429573754133627542447560336125520001
theorem nineOuterRepairMask134OK : binaryLPSlots 9 nineOuterRepairShape134 nineOuterRepairMask134 := by decide +kernel

end UnionClosedBoundary.FiniteMask
