import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape104 : OmissionShape := [(1,0), (1,0), (1,1), (1,2), (2,0)]
def nineOuterRepairMask104 : ℕ := 13358706318482801804304213321334688183631925891846161059128526765848406805293945805460933284357008673883044579603916429507403311050398609048855968714123265
theorem nineOuterRepairMask104OK : binaryLPSlots 9 nineOuterRepairShape104 nineOuterRepairMask104 := by decide +kernel

end UnionClosedBoundary.FiniteMask
