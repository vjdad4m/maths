import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape70 : OmissionShape := [(1,2), (1,2), (1,2)]
def nineOuterRepairMask70 : ℕ := 11199292869120256318240957575069168579423964037460857958937873687064528208266167438769685944631894733939701246415937697008736783620900575201055548838510721
theorem nineOuterRepairMask70OK : binaryLPSlots 9 nineOuterRepairShape70 nineOuterRepairMask70 := by decide +kernel

end UnionClosedBoundary.FiniteMask
