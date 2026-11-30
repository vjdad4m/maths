import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape20 : OmissionShape := [(1,0), (1,1), (2,0), (3,1)]
def nineOuterRepairMask20 : ℕ := 12726943442085097317397393766993832343557716571924784569099026497933381457953455482742592065215736423167456615946919965054413733804665550817472055460495489
theorem nineOuterRepairMask20OK : binaryLPSlots 9 nineOuterRepairShape20 nineOuterRepairMask20 := by decide +kernel

end UnionClosedBoundary.FiniteMask
