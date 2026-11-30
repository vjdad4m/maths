import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape130 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,3)]
def nineOuterRepairMask130 : ℕ := 13407604142197185022842399666194491034943958943598105306223714504823910218223635205234622675472341685905061572286648181056724069223881886953406193717477505
theorem nineOuterRepairMask130OK : binaryLPSlots 9 nineOuterRepairShape130 nineOuterRepairMask130 := by decide +kernel

end UnionClosedBoundary.FiniteMask
