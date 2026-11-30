import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape132 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,1), (2,0)]
def nineOuterRepairMask132 : ℕ := 13407807929942597098847186274079469564861541641643290203801751389030230341020753291217174208307856800111845068460976842225096783325980769212006345774524545
theorem nineOuterRepairMask132OK : binaryLPSlots 9 nineOuterRepairShape132 nineOuterRepairMask132 := by decide +kernel

end UnionClosedBoundary.FiniteMask
