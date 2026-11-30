import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape84 : OmissionShape := [(1,1), (1,2), (1,3)]
def nineOuterRepairMask84 : ℕ := 11577379251847148535770985750404878170600793299837408141780664016485197336662332277005465086949885039244914764162769889128453686502432251960851329100285953
theorem nineOuterRepairMask84OK : binaryLPSlots 9 nineOuterRepairShape84 nineOuterRepairMask84 := by decide +kernel

end UnionClosedBoundary.FiniteMask
