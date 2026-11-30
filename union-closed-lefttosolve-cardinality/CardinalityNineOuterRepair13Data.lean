import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape13 : OmissionShape := [(1,0), (1,0), (2,1), (2,2)]
def nineOuterRepairMask13 : ℕ := 12572888784842315668593669272041407232424062199079333526517898358173507307552857591496446712484199893658453729511350867594850883138096150101079409031643137
theorem nineOuterRepairMask13OK : binaryLPSlots 9 nineOuterRepairShape13 nineOuterRepairMask13 := by decide +kernel

end UnionClosedBoundary.FiniteMask
