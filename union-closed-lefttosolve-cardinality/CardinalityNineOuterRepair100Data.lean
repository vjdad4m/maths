import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape100 : OmissionShape := [(1,0), (1,0), (1,0), (1,2), (2,1)]
def nineOuterRepairMask100 : ℕ := 13407604139087630802801079279297500413561137065414865387177116176413700390390267699160950142023675394574331689140102826266087394107291737243481455209218177
theorem nineOuterRepairMask100OK : binaryLPSlots 9 nineOuterRepairShape100 nineOuterRepairMask100 := by decide +kernel

end UnionClosedBoundary.FiniteMask
