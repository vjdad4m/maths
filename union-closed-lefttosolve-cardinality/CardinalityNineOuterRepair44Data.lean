import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape44 : OmissionShape := [(1,1), (1,1), (4,1)]
def nineOuterRepairMask44 : ℕ := 11577368819389673267636024484611063026549222296470687085754373451824507219318844826702632359233318340382592884064897749892488899381761073716156269343066113
theorem nineOuterRepairMask44OK : binaryLPSlots 9 nineOuterRepairShape44 nineOuterRepairMask44 := by decide +kernel

end UnionClosedBoundary.FiniteMask
