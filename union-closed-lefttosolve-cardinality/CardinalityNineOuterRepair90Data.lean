import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape90 : OmissionShape := [(1,0), (1,2), (1,4)]
def nineOuterRepairMask90 : ℕ := 12737570973005907918434428626586665925792487738782036615024874817183381844981972885963265810576717388831279673832860733993070212131112334436469253370601473
theorem nineOuterRepairMask90OK : binaryLPSlots 9 nineOuterRepairShape90 nineOuterRepairMask90 := by decide +kernel

end UnionClosedBoundary.FiniteMask
