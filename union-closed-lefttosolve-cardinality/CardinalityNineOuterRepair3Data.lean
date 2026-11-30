import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape3 : OmissionShape := [(1,0), (1,1), (2,1), (2,1)]
def nineOuterRepairMask3 : ℕ := 12726943442085097494019203770826306747043401888709886417035904664015803312393204798385461281125887355575208952019008042437809573750255693109196880200335489
theorem nineOuterRepairMask3OK : binaryLPSlots 9 nineOuterRepairShape3 nineOuterRepairMask3 := by decide +kernel

end UnionClosedBoundary.FiniteMask
