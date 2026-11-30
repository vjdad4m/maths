import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape29 : OmissionShape := [(1,1), (1,3), (2,1)]
def nineOuterRepairMask29 : ℕ := 11577379249310727838639242062261203351440084910271151207495606530768218818073938121378705846399876419956867932216376266077770959484844973617193495776724993
theorem nineOuterRepairMask29OK : binaryLPSlots 9 nineOuterRepairShape29 nineOuterRepairMask29 := by decide +kernel

end UnionClosedBoundary.FiniteMask
