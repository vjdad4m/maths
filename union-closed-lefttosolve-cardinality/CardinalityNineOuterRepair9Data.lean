import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape9 : OmissionShape := [(1,1), (1,1), (2,0), (3,0)]
def nineOuterRepairMask9 : ℕ := 11577368819389714398712593648709392322234186870759281623965333386466220482045389457339760752489495002638589251672317571636622385163937378436103046762121217
theorem nineOuterRepairMask9OK : binaryLPSlots 9 nineOuterRepairShape9 nineOuterRepairMask9 := by decide +kernel

end UnionClosedBoundary.FiniteMask
