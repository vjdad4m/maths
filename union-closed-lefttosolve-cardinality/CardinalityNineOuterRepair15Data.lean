import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape15 : OmissionShape := [(1,0), (1,0), (2,1), (4,0)]
def nineOuterRepairMask15 : ℕ := 12572888784842315668593669271882715065614603144952506304830546702034098298008655755443444522047619044559113390713604227063064749745931312070093325059227649
theorem nineOuterRepairMask15OK : binaryLPSlots 9 nineOuterRepairShape15 nineOuterRepairMask15 := by decide +kernel

end UnionClosedBoundary.FiniteMask
