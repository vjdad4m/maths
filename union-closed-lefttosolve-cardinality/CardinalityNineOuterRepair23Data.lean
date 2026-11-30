import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape23 : OmissionShape := [(1,0), (1,3), (2,2)]
def nineOuterRepairMask23 : ℕ := 12737417532821117534532125302180003186709270320242486508163224210130412568429785739698479523119719243230743104658382664288055682619739720673616479073083393
theorem nineOuterRepairMask23OK : binaryLPSlots 9 nineOuterRepairShape23 nineOuterRepairMask23 := by decide +kernel

end UnionClosedBoundary.FiniteMask
