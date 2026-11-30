import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape141 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,1)]
def nineOuterRepairMask141 : ℕ := 13407807929942597099574024998205846127439963814395998898509146416585202175328690283939881199138457659591525684223427480445644411742534381842556955965057153
theorem nineOuterRepairMask141OK : binaryLPSlots 9 nineOuterRepairShape141 nineOuterRepairMask141 := by decide +kernel

end UnionClosedBoundary.FiniteMask
