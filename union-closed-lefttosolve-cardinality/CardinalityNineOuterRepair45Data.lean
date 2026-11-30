import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape45 : OmissionShape := [(1,1), (1,1), (5,0)]
def nineOuterRepairMask45 : ℕ := 11577368819389673267636024484611063026549222296470687085754373451824507212796508024143085703414411896813220410505906053646287208167194281718425502984751105
theorem nineOuterRepairMask45OK : binaryLPSlots 9 nineOuterRepairShape45 nineOuterRepairMask45 := by decide +kernel

end UnionClosedBoundary.FiniteMask
