import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape131 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,4)]
def nineOuterRepairMask131 : ℕ := 13407807926820896182633840569931369785042158803279528387535321716908596441030966118216810036602183642070939545238358208593479407547168069018329503852718209
theorem nineOuterRepairMask131OK : binaryLPSlots 9 nineOuterRepairShape131 nineOuterRepairMask131 := by decide +kernel

end UnionClosedBoundary.FiniteMask
