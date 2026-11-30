import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape82 : OmissionShape := [(1,0), (1,1), (1,3), (2,0)]
def nineOuterRepairMask82 : ℕ := 12776658061954095235613135330455665381843568648721356639088843121771900221943268875926631410540596932994013913809274893406045338785946009845535918753054849
theorem nineOuterRepairMask82OK : binaryLPSlots 9 nineOuterRepairShape82 nineOuterRepairMask82 := by decide +kernel

end UnionClosedBoundary.FiniteMask
