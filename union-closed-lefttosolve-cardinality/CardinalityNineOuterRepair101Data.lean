import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape101 : OmissionShape := [(1,0), (1,0), (1,0), (1,2), (3,0)]
def nineOuterRepairMask101 : ℕ := 13407604139087630802801079279297500413561137065414865387174980221844033072092908980723824603187951628507772693837615216119524661030969933356730991551971457
theorem nineOuterRepairMask101OK : binaryLPSlots 9 nineOuterRepairShape101 nineOuterRepairMask101 := by decide +kernel

end UnionClosedBoundary.FiniteMask
