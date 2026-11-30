import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape37 : OmissionShape := [(1,0), (1,2), (3,2)]
def nineOuterRepairMask37 : ℕ := 12737376616062868542821948583424345929206096596664684968595993385134682910729078929453430252641878878812223209465127190985859241221773082034282368891674625
theorem nineOuterRepairMask37OK : binaryLPSlots 9 nineOuterRepairShape37 nineOuterRepairMask37 := by decide +kernel

end UnionClosedBoundary.FiniteMask
