import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape133 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,1), (1,1)]
def nineOuterRepairMask133 : ℕ := 13407604142197185022842399666194491034983360350906967183644560147060058367166564615942824931025164429304876363139822835696012687742736044059951635735511169
theorem nineOuterRepairMask133OK : binaryLPSlots 9 nineOuterRepairShape133 nineOuterRepairMask133 := by decide +kernel

end UnionClosedBoundary.FiniteMask
