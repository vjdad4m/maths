import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape123 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (3,0)]
def nineOuterRepairMask123 : ℕ := 13407807926820896182633829479421821047621949455220954100945162936251687617908378541177855189579502506557048413521928144304200726570469486903724491103332481
theorem nineOuterRepairMask123OK : binaryLPSlots 9 nineOuterRepairShape123 nineOuterRepairMask123 := by decide +kernel

end UnionClosedBoundary.FiniteMask
