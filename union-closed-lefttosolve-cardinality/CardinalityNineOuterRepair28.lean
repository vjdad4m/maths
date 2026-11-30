import CardinalityNineOuterRepair28Data
import CardinalityNineOuterRepair28C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes28 : NineOuterRoutes := [
  (491,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(0,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases28 : Array (NineOuterCase nineOuterRepairShape28) := #[nineOuterRepairCase28_0, nineOuterRepairCase28_1, nineOuterRepairCase28_2]

def nineOuterRepairBoard28 : NineOuterBoard where
  s := nineOuterRepairShape28
  cases := nineOuterRepairCases28
  routes := nineOuterRepairRoutes28
  checked := by decide +kernel

#print axioms nineOuterRepairBoard28
end UnionClosedBoundary.FiniteMask
