import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape110 : OmissionShape := [(1,0), (1,0), (1,0), (1,3), (2,0)]
def nineOuterRepairMask110 : ℕ := 13407604139087630802803907445539895771072357323038282620239515821123606090375286091491920144229907808371705747665115491135302607144968292407138062365622401
theorem nineOuterRepairMask110OK : binaryLPSlots 9 nineOuterRepairShape110 nineOuterRepairMask110 := by decide +kernel

end UnionClosedBoundary.FiniteMask
