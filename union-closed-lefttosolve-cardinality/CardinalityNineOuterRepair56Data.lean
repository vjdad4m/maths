import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape56 : OmissionShape := [(1,0), (1,0), (1,0), (2,0), (2,0), (2,0)]
def nineOuterRepairMask56 : ℕ := 13355434476262139160231832965532467420350930480365166844126705051509971694447011068579784003821585243809743040142027608590805320530176747319906747486830721
theorem nineOuterRepairMask56OK : binaryLPSlots 9 nineOuterRepairShape56 nineOuterRepairMask56 := by decide +kernel

end UnionClosedBoundary.FiniteMask
