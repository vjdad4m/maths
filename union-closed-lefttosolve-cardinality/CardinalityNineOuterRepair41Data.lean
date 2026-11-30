import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape41 : OmissionShape := [(1,0), (1,4), (3,0)]
def nineOuterRepairMask41 : ℕ := 12737417533445467244449956003436432442995532767985172801966655099398212216513571588125652725635878671640292055134409035198913684350096023386529260143386625
theorem nineOuterRepairMask41OK : binaryLPSlots 9 nineOuterRepairShape41 nineOuterRepairMask41 := by decide +kernel

end UnionClosedBoundary.FiniteMask
