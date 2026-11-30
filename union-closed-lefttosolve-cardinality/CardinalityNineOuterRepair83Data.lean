import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape83 : OmissionShape := [(1,0), (1,3), (1,3)]
def nineOuterRepairMask83 : ℕ := 12737417535786778657186950177133399176902913549134769131562417618610164095320864756068778100981972939904919591030615458442821230001933840728885044304683009
theorem nineOuterRepairMask83OK : binaryLPSlots 9 nineOuterRepairShape83 nineOuterRepairMask83 := by decide +kernel

end UnionClosedBoundary.FiniteMask
