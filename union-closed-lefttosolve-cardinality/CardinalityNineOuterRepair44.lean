import CardinalityNineOuterRepair44Data
import CardinalityNineOuterRepair44C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes44 : NineOuterRoutes := [
  (499,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(0,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases44 : Array (NineOuterCase nineOuterRepairShape44) := #[nineOuterRepairCase44_0]

def nineOuterRepairBoard44 : NineOuterBoard where
  s := nineOuterRepairShape44
  cases := nineOuterRepairCases44
  routes := nineOuterRepairRoutes44
  checked := by decide +kernel

#print axioms nineOuterRepairBoard44
end UnionClosedBoundary.FiniteMask
