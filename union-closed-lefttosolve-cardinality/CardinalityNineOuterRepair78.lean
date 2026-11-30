import CardinalityNineOuterRepair78Data
import CardinalityNineOuterRepair78C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes78 : NineOuterRoutes := [
  (475,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(0,[0, 1, 2, 3, 5, 4, 6, 7, 8]))]),
  (499,[
    (512,(0,[0, 1, 2, 5, 3, 4, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases78 : Array (NineOuterCase nineOuterRepairShape78) := #[nineOuterRepairCase78_0, nineOuterRepairCase78_1, nineOuterRepairCase78_2]

def nineOuterRepairBoard78 : NineOuterBoard where
  s := nineOuterRepairShape78
  cases := nineOuterRepairCases78
  routes := nineOuterRepairRoutes78
  checked := by decide +kernel

#print axioms nineOuterRepairBoard78
end UnionClosedBoundary.FiniteMask
