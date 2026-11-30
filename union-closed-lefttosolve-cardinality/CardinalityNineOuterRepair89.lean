import CardinalityNineOuterRepair89Data
import CardinalityNineOuterRepair89C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes89 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (443,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (475,[
    (512,(1,[0, 1, 2, 3, 4, 6, 5, 7, 8]))]),
  (491,[
    (512,(1,[0, 1, 2, 3, 6, 4, 5, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 6, 3, 4, 5, 7, 8]))]),
  (505,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases89 : Array (NineOuterCase nineOuterRepairShape89) := #[nineOuterRepairCase89_0, nineOuterRepairCase89_1, nineOuterRepairCase89_2, nineOuterRepairCase89_3]

def nineOuterRepairBoard89 : NineOuterBoard where
  s := nineOuterRepairShape89
  cases := nineOuterRepairCases89
  routes := nineOuterRepairRoutes89
  checked := by decide +kernel

#print axioms nineOuterRepairBoard89
end UnionClosedBoundary.FiniteMask
