import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape113 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (2,3)]
def nineOuterRepairMask113 : ℕ := 13407603343029651224082945886447369134639176295357475389535179716252847018498589405906256469988048145424500505344028247902366148568608333957568351761918081
theorem nineOuterRepairMask113OK : binaryLPSlots 9 nineOuterRepairShape113 nineOuterRepairMask113 := by decide +kernel

end UnionClosedBoundary.FiniteMask
