import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape139 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,1), (1,1)]
def nineOuterRepairMask139 : ℕ := 13407807929942597098847186274079469564900943647839684683009758455059029450276480628474253214996998555979674597572560006584507711285257214184969042584463489
theorem nineOuterRepairMask139OK : binaryLPSlots 9 nineOuterRepairShape139 nineOuterRepairMask139 := by decide +kernel

end UnionClosedBoundary.FiniteMask
