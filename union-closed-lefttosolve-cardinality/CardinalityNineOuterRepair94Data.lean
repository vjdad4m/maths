import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape94 : OmissionShape := [(1,0), (1,1), (1,5)]
def nineOuterRepairMask94 : ℕ := 12776658061954095235613135330455665381843714749087660505088821788077121332497124573573898982195492029606673212224849925031067407443689065487380343701897345
theorem nineOuterRepairMask94OK : binaryLPSlots 9 nineOuterRepairShape94 nineOuterRepairMask94 := by decide +kernel

end UnionClosedBoundary.FiniteMask
