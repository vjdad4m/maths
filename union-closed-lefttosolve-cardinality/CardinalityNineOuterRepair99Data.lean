import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape99 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (2,0), (3,0)]
def nineOuterRepairMask99 : ℕ := 13407603343029651224082945886447366552468102220841674552060791381400338569171474987837940605319038240610718454263997102921169273387383344745666670990780545
theorem nineOuterRepairMask99OK : binaryLPSlots 9 nineOuterRepairShape99 nineOuterRepairMask99 := by decide +kernel

end UnionClosedBoundary.FiniteMask
