import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape2 : OmissionShape := [(1,0), (1,0), (2,0), (2,0), (3,0)]
def nineOuterRepairMask2 : ℕ := 12572888738016132081727587387680215327411722316042192867885800478278138502608270319334411229112405509677755437656121796902730719402176599547475346728214529
theorem nineOuterRepairMask2OK : binaryLPSlots 9 nineOuterRepairShape2 nineOuterRepairMask2 := by decide +kernel

end UnionClosedBoundary.FiniteMask
