import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape121 : OmissionShape := [(1,0), (1,1), (1,1), (1,1), (1,1)]
def nineOuterRepairMask121 : ℕ := 12776658064917317492355698505432397339217583298807985458333549550627299642524898233465483730603018448142979383541410315041264473960514032202506688507412609
theorem nineOuterRepairMask121OK : binaryLPSlots 9 nineOuterRepairShape121 nineOuterRepairMask121 := by decide +kernel

end UnionClosedBoundary.FiniteMask
