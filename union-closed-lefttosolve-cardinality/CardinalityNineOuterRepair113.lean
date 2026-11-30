import CardinalityNineOuterRepair113Data
import CardinalityNineOuterRepair113C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes113 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(1,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 2, 3, 1, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[2, 0, 3, 1, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases113 : Array (NineOuterCase nineOuterRepairShape113) := #[nineOuterRepairCase113_0, nineOuterRepairCase113_1]

def nineOuterRepairBoard113 : NineOuterBoard where
  s := nineOuterRepairShape113
  cases := nineOuterRepairCases113
  routes := nineOuterRepairRoutes113
  checked := by decide +kernel

#print axioms nineOuterRepairBoard113
end UnionClosedBoundary.FiniteMask
