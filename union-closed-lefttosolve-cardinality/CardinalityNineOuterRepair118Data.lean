import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape118 : OmissionShape := [(1,0), (1,0), (1,0), (1,5)]
def nineOuterRepairMask118 : ℕ := 13407604139087630802803907445539895771072510638237490380856882865371624205939217431446330090461619575183658149010369496159463341411990978602485493847818369
theorem nineOuterRepairMask118OK : binaryLPSlots 9 nineOuterRepairShape118 nineOuterRepairMask118 := by decide +kernel

end UnionClosedBoundary.FiniteMask
