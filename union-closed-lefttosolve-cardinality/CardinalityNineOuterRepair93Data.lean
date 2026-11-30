import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape93 : OmissionShape := [(1,0), (1,0), (1,0), (3,3)]
def nineOuterRepairMask93 : ℕ := 13355433680216259014997688658436361641129580133181058321731792649658720328556526027755107493713975735074142548313046243863165871244510989505898669164986497
theorem nineOuterRepairMask93OK : binaryLPSlots 9 nineOuterRepairShape93 nineOuterRepairMask93 := by decide +kernel

end UnionClosedBoundary.FiniteMask
