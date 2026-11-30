import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape115 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (4,1)]
def nineOuterRepairMask115 : ℕ := 13407603343029603590707149173849794402532352280464515686174218738011258029267400259912499742346681256407148042641714197690356453692256554129747003756832897
theorem nineOuterRepairMask115OK : binaryLPSlots 9 nineOuterRepairShape115 nineOuterRepairMask115 := by decide +kernel

end UnionClosedBoundary.FiniteMask
