import CardinalityNineOuterRepair37Data
import CardinalityNineOuterRepair37C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes37 : NineOuterRoutes := [
  (501,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(0,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases37 : Array (NineOuterCase nineOuterRepairShape37) := #[nineOuterRepairCase37_0, nineOuterRepairCase37_1]

def nineOuterRepairBoard37 : NineOuterBoard where
  s := nineOuterRepairShape37
  cases := nineOuterRepairCases37
  routes := nineOuterRepairRoutes37
  checked := by decide +kernel

#print axioms nineOuterRepairBoard37
end UnionClosedBoundary.FiniteMask
