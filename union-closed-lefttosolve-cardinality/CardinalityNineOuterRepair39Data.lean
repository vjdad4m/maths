import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape39 : OmissionShape := [(1,0), (1,2), (5,0)]
def nineOuterRepairMask39 : ℕ := 12737376616062868542821948583424343476115994821537198170527514830393574626897414569529844542382404182503565879193610153810178573455642417881698799949242369
theorem nineOuterRepairMask39OK : binaryLPSlots 9 nineOuterRepairShape39 nineOuterRepairMask39 := by decide +kernel

end UnionClosedBoundary.FiniteMask
