import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape142 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)]
def nineOuterRepairMask142 : ℕ := 13407807929942597099574024998205846127439963814395998898509146416585202175328806076029118515333874953474797523926483559476700155044019557625371492522453121
theorem nineOuterRepairMask142OK : binaryLPSlots 9 nineOuterRepairShape142 nineOuterRepairMask142 := by decide +kernel

end UnionClosedBoundary.FiniteMask
