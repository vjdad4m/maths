import CardinalityNineOuterRepair29Data
import CardinalityNineOuterRepair29C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes29 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (475,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(1,[0, 1, 2, 3, 5, 4, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 5, 3, 4, 6, 7, 8]))]),
  (506,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases29 : Array (NineOuterCase nineOuterRepairShape29) := #[nineOuterRepairCase29_0, nineOuterRepairCase29_1, nineOuterRepairCase29_2, nineOuterRepairCase29_3]

def nineOuterRepairBoard29 : NineOuterBoard where
  s := nineOuterRepairShape29
  cases := nineOuterRepairCases29
  routes := nineOuterRepairRoutes29
  checked := by decide +kernel

#print axioms nineOuterRepairBoard29
end UnionClosedBoundary.FiniteMask
