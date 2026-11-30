import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape60 : OmissionShape := [(1,0), (1,0), (1,0), (3,0), (3,0)]
def nineOuterRepairMask60 : ℕ := 13355433680216259014997688658436361631121470559296860601270375757098331261111072974986760445606159409354335603250154307712049416305087795083590287533015169
theorem nineOuterRepairMask60OK : binaryLPSlots 9 nineOuterRepairShape60 nineOuterRepairMask60 := by decide +kernel

end UnionClosedBoundary.FiniteMask
