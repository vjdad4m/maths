import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape4 : OmissionShape := [(1,0), (1,1), (2,1), (3,0)]
def nineOuterRepairMask4 : ℕ := 12726943442085097494019203770826306747043401888709886417033877144951198037788825603484546819753193775695621743170444249850938807366941753617299153738530945
theorem nineOuterRepairMask4OK : binaryLPSlots 9 nineOuterRepairShape4 nineOuterRepairMask4 := by decide +kernel

end UnionClosedBoundary.FiniteMask
