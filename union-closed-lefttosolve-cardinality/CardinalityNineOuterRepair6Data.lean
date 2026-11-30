import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape6 : OmissionShape := [(1,0), (1,2), (2,0), (2,1)]
def nineOuterRepairMask6 : ℕ := 12737376616062913795074084503613742186466950120811502493887019043294299439680902010798925123157198936542243508176978818330857650208824735762862477718642689
theorem nineOuterRepairMask6OK : binaryLPSlots 9 nineOuterRepairShape6 nineOuterRepairMask6 := by decide +kernel

end UnionClosedBoundary.FiniteMask
