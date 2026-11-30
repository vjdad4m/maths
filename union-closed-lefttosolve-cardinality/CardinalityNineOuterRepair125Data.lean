import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape125 : OmissionShape := [(1,0), (1,0), (1,0), (1,2), (1,2)]
def nineOuterRepairMask125 : ℕ := 13407604139087630803527906956068722947205472834801724636882974224815406632781160438019135598959842814132788502346511745056615574977880777057863999699812481
theorem nineOuterRepairMask125OK : binaryLPSlots 9 nineOuterRepairShape125 nineOuterRepairMask125 := by decide +kernel

end UnionClosedBoundary.FiniteMask
