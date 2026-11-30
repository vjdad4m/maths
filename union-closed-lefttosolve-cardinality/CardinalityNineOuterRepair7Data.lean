import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape7 : OmissionShape := [(1,0), (1,2), (2,0), (3,0)]
def nineOuterRepairMask7 : ℕ := 12737376616062913795074084503613742186466950120811502493884989862128689692195725356951283194423712547832192267399438401324011257981614399336530695921131521
theorem nineOuterRepairMask7OK : binaryLPSlots 9 nineOuterRepairShape7 nineOuterRepairMask7 := by decide +kernel

end UnionClosedBoundary.FiniteMask
