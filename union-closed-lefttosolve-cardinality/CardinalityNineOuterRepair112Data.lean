import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape112 : OmissionShape := [(1,0), (1,1), (1,1), (1,3)]
def nineOuterRepairMask112 : ℕ := 12776658064917317492355698505432397339180036075372481786908978997437558465296930206790608640017387067863074211707065362574120983212191620035653057296466049
theorem nineOuterRepairMask112OK : binaryLPSlots 9 nineOuterRepairShape112 nineOuterRepairMask112 := by decide +kernel

end UnionClosedBoundary.FiniteMask
