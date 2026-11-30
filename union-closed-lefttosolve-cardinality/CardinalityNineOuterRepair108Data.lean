import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape108 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (3,1)]
def nineOuterRepairMask108 : ℕ := 13407604139075483921285168176157087999789760246357042065741862207096780034267237914514131597492308482174037166153548068373033710126909118229539224640028801
theorem nineOuterRepairMask108OK : binaryLPSlots 9 nineOuterRepairShape108 nineOuterRepairMask108 := by decide +kernel

end UnionClosedBoundary.FiniteMask
