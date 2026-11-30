import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape43 : OmissionShape := [(1,1), (1,1), (3,2)]
def nineOuterRepairMask43 : ℕ := 11577368819389673267636024484611065256229948938041476750200694638751325221171130663801328405091345499839496489568219253766910352579332320569037624640063489
theorem nineOuterRepairMask43OK : binaryLPSlots 9 nineOuterRepairShape43 nineOuterRepairMask43 := by decide +kernel

end UnionClosedBoundary.FiniteMask
