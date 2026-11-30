import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape122 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (2,1)]
def nineOuterRepairMask122 : ℕ := 13407807926820896182633829479421821047621949455220954100947298923286613889074082564870019625758359767126142268863266609818182665301307910480101574222866561
theorem nineOuterRepairMask122OK : binaryLPSlots 9 nineOuterRepairShape122 nineOuterRepairMask122 := by decide +kernel

end UnionClosedBoundary.FiniteMask
