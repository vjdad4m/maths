import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape135 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (3,0)]
def nineOuterRepairMask135 : ℕ := 13407807929942597098847186273910239236930042012704388843369920083034445969792056777621235010053505504363840807472722485292991361205680410459360447796144257
theorem nineOuterRepairMask135OK : binaryLPSlots 9 nineOuterRepairShape135 nineOuterRepairMask135 := by decide +kernel

end UnionClosedBoundary.FiniteMask
