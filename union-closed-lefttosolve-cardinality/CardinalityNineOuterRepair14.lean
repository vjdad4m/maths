import CardinalityNineOuterRepair14Data
import CardinalityNineOuterRepair14C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes14 : NineOuterRoutes := [
  (499,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases14 : Array (NineOuterCase nineOuterRepairShape14) := #[nineOuterRepairCase14_0, nineOuterRepairCase14_1]

def nineOuterRepairBoard14 : NineOuterBoard where
  s := nineOuterRepairShape14
  cases := nineOuterRepairCases14
  routes := nineOuterRepairRoutes14
  checked := by decide +kernel

#print axioms nineOuterRepairBoard14
end UnionClosedBoundary.FiniteMask
