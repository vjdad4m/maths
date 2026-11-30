import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape38 : OmissionShape := [(1,0), (1,2), (4,1)]
def nineOuterRepairMask38 : ℕ := 12737376616062868542821948583424343476115994821537198170527514830393574634074671428815651599517028117282077159570696883325243294877381305028186227551035393
theorem nineOuterRepairMask38OK : binaryLPSlots 9 nineOuterRepairShape38 nineOuterRepairMask38 := by decide +kernel

end UnionClosedBoundary.FiniteMask
