import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape72 : OmissionShape := [(1,0), (1,0), (1,0), (2,0), (3,1)]
def nineOuterRepairMask72 : ℕ := 13355434476262139160231832965363898138301307513748230720659472250917745974395246908580116927492253708209279725362229457696643068068083781958656324173561985
theorem nineOuterRepairMask72OK : binaryLPSlots 9 nineOuterRepairShape72 nineOuterRepairMask72 := by decide +kernel

end UnionClosedBoundary.FiniteMask
