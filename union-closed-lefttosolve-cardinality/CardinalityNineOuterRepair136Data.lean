import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape136 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (1,2)]
def nineOuterRepairMask136 : ℕ := 13407807926820896183360668203548200192332043696293069013939164820589447452612350122596370759604976038836700652043676586048282382283168985928761531468671105
theorem nineOuterRepairMask136OK : binaryLPSlots 9 nineOuterRepairShape136 nineOuterRepairMask136 := by decide +kernel

end UnionClosedBoundary.FiniteMask
