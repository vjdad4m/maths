import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape140 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,2)]
def nineOuterRepairMask140 : ℕ := 13407807929942597099574024998205846127400561808199604419301139350556900381688400588081754856699721052333727193148554493392744261300401812009177233270302849
theorem nineOuterRepairMask140OK : binaryLPSlots 9 nineOuterRepairShape140 nineOuterRepairMask140 := by decide +kernel

end UnionClosedBoundary.FiniteMask
