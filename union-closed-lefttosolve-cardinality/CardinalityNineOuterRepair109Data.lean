import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape109 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (4,0)]
def nineOuterRepairMask109 : ℕ := 13407604139075483921285168176157087999789760246357042065741862207096282726181065083682427224464189339870662573524595514308004645072646250327880573353721985
theorem nineOuterRepairMask109OK : binaryLPSlots 9 nineOuterRepairShape109 nineOuterRepairMask109 := by decide +kernel

end UnionClosedBoundary.FiniteMask
