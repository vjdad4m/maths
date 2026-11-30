import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape14 : OmissionShape := [(1,0), (1,0), (2,1), (3,1)]
def nineOuterRepairMask14 : ℕ := 12572888784842315668593669271882715065614603144952506304830546702034564644783421310728922288376718286387967278624426911089370377695075467366933977295749121
theorem nineOuterRepairMask14OK : binaryLPSlots 9 nineOuterRepairShape14 nineOuterRepairMask14 := by decide +kernel

end UnionClosedBoundary.FiniteMask
