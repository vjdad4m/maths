import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape33 : OmissionShape := [(1,0), (1,0), (2,0), (3,2)]
def nineOuterRepairMask33 : ℕ := 12572888738016087413853785801158759040127997351949859676252109753372386688113569099785125328725040249937174130694424862711123039811304532006998840925282305
theorem nineOuterRepairMask33OK : binaryLPSlots 9 nineOuterRepairShape33 nineOuterRepairMask33 := by decide +kernel

end UnionClosedBoundary.FiniteMask
