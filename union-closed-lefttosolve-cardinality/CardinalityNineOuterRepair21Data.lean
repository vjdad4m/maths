import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape21 : OmissionShape := [(1,0), (1,1), (2,0), (4,0)]
def nineOuterRepairMask21 : ℕ := 12726943442085097317397393766993832343557716571924784569099026497932909389386707202589199808197498407431196419725897818585646057044260498258394648756093057
theorem nineOuterRepairMask21OK : binaryLPSlots 9 nineOuterRepairShape21 nineOuterRepairMask21 := by decide +kernel

end UnionClosedBoundary.FiniteMask
