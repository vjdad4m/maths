import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape114 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (3,2)]
def nineOuterRepairMask114 : ℕ := 13407603343029603590707149173849796984703426354980316383668832660822845131363033610595081679670141210246278615962119872248673961692084132133873186930485377
theorem nineOuterRepairMask114OK : binaryLPSlots 9 nineOuterRepairShape114 nineOuterRepairMask114 := by decide +kernel

end UnionClosedBoundary.FiniteMask
