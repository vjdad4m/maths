import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape10 : OmissionShape := [(1,1), (1,2), (2,0), (2,0)]
def nineOuterRepairMask10 : ℕ := 11577379249151579873366069530673534835471610568674681108459460845704023151240229513702188578631680910402917798651263667113384862607783904913309221549246465
theorem nineOuterRepairMask10OK : binaryLPSlots 9 nineOuterRepairShape10 nineOuterRepairMask10 := by decide +kernel

end UnionClosedBoundary.FiniteMask
