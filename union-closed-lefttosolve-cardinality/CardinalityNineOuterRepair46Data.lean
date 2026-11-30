import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape46 : OmissionShape := [(1,1), (1,4), (2,0)]
def nineOuterRepairMask46 : ℕ := 11577379249310727838676296585460587232093345584160995672269081971147636975968853940510109636551431003341807985645787136487943356533307085786701381035886593
theorem nineOuterRepairMask46OK : binaryLPSlots 9 nineOuterRepairShape46 nineOuterRepairMask46 := by decide +kernel

end UnionClosedBoundary.FiniteMask
