import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape65 : OmissionShape := [(1,0), (1,1), (1,2), (3,0)]
def nineOuterRepairMask65 : ℕ := 12776658061954095235610440254389382747040612968218871721896157623169019751053242675748585798332048022460348096480550970655076441688336054139930417423188097
theorem nineOuterRepairMask65OK : binaryLPSlots 9 nineOuterRepairShape65 nineOuterRepairMask65 := by decide +kernel

end UnionClosedBoundary.FiniteMask
