import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape97 : OmissionShape := [(1,0), (1,1), (1,1), (1,1), (2,0)]
def nineOuterRepairMask97 : ℕ := 12776658064917317492355698505432397339180036075363739642711211006572129143619913247008835796674426819697685534128059214614574816979297967126203983361736833
theorem nineOuterRepairMask97OK : binaryLPSlots 9 nineOuterRepairShape97 nineOuterRepairMask97 := by decide +kernel

end UnionClosedBoundary.FiniteMask
