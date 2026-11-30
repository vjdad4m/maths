import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape89 : OmissionShape := [(1,0), (1,0), (1,4), (2,0)]
def nineOuterRepairMask89 : ℕ := 13358514518435455198472649906300677575498383674985209541727752895954987835934074506630198110892873972071970094479215497580152233766779088295051081321809921
theorem nineOuterRepairMask89OK : binaryLPSlots 9 nineOuterRepairShape89 nineOuterRepairMask89 := by decide +kernel

end UnionClosedBoundary.FiniteMask
