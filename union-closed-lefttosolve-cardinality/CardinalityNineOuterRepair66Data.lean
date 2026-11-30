import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape66 : OmissionShape := [(1,0), (1,2), (1,2), (2,0)]
def nineOuterRepairMask66 : ℕ := 12737570973005907918434428626586665925792487167618315150339144938344619393204434486771837234929154024175039167934175165836360652267404944033754507141767169
theorem nineOuterRepairMask66OK : binaryLPSlots 9 nineOuterRepairShape66 nineOuterRepairMask66 := by decide +kernel

end UnionClosedBoundary.FiniteMask
