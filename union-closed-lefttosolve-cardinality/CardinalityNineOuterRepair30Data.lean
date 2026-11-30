import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape30 : OmissionShape := [(1,1), (1,3), (3,0)]
def nineOuterRepairMask30 : ℕ := 11577379249310727838639242062261203351440084910271151207493762147845297186620234323000840730518238727377483945549639101843415765846172663210254149114923009
theorem nineOuterRepairMask30OK : binaryLPSlots 9 nineOuterRepairShape30 nineOuterRepairMask30 := by decide +kernel

end UnionClosedBoundary.FiniteMask
